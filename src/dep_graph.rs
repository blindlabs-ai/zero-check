//! Zero-dependency Cargo dependency graph resolver, RFC 6234 SHA-256 `.crate` verifier,
//! deterministic Kahn topological sorter, and bottom-up supply-chain auditor.
use crate::catalyze::catalyze_preloaded;
use crate::lint_rs::{scan_rust_source_with_opts, LintKind, LintOptions, Severity};
use crate::perf_lint::{
    analyze_preloaded, collect_crate_items, load_crate_sources, resolve_cpu_profile, PerfOptions,
    PerfSeverity, PreloadedCrate,
};
use crate::tri_oracle::{FindingSeverity, ProvenCertEntry};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{env, fs};

pub const DEP_GRAPH_SCHEMA_V1: &str = "tri_oracle_deps_v1";

const SHA256_IV: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
    0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];
const SHA256_K: [u32; 64] = [
    0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5,
    0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5,
    0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3,
    0x72be_5d74, 0x80de_b1fe, 0x9bdc_06a7, 0xc19b_f174,
    0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc,
    0x2de9_2c6f, 0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da,
    0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
    0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967,
    0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc, 0x5338_0d13,
    0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85,
    0xa2bf_e8a1, 0xa81a_664b, 0xc24b_8b70, 0xc76c_51a3,
    0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070,
    0x19a4_c116, 0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5,
    0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
    0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208,
    0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7, 0xc671_78f2,
];

const DEP_ORIGIN_ALL: [(DepOrigin, &str); 4] = [
    (DepOrigin::Root, "Root"),
    (DepOrigin::WorkspacePath, "Path"),
    (DepOrigin::RegistryCached, "Registry"),
    (DepOrigin::RegistryUncached, "Uncached"),
];

const LOCK_SHA256_ALL: [(LockSha256Status, &str); 4] = [
    (LockSha256Status::Verified, "Verified"),
    (LockSha256Status::Mismatch, "MISMATCH"),
    (LockSha256Status::NoTarball, "NoTarball"),
    (LockSha256Status::Local, "Local"),
];

const DEP_STATUS_ALL: [(DepStatus, &str); 5] = [
    (DepStatus::Clean, "Clean"),
    (DepStatus::Findings, "Findings"),
    (DepStatus::Tampered, "Tampered"),
    (DepStatus::Uncached, "Uncached"),
    (DepStatus::Error, "Error"),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepOrigin { Root, WorkspacePath, RegistryCached, RegistryUncached }

impl DepOrigin {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        let i = self as usize;
        if i < DEP_ORIGIN_ALL.len() { DEP_ORIGIN_ALL[i].1 } else { "" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockSha256Status { Verified, Mismatch, NoTarball, Local }

impl LockSha256Status {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        let i = self as usize;
        if i < LOCK_SHA256_ALL.len() { LOCK_SHA256_ALL[i].1 } else { "" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepStatus { Clean, Findings, Tampered, Uncached, Error }

impl DepStatus {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        let i = self as usize;
        if i < DEP_STATUS_ALL.len() { DEP_STATUS_ALL[i].1 } else { "" }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportedFnContract {
    pub crate_name: String,
    pub file: String,
    pub fn_name: String,
    pub line: usize,
    pub weight: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CargoDepSpec {
    pub name: String,
    pub package: Option<String>,
    pub path: Option<String>,
    pub optional: bool,
    pub default_features: bool,
    pub features: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CargoManifest {
    pub package_name: Option<String>,
    pub package_version: Option<String>,
    pub workspace_members: Vec<String>,
    pub deps: Vec<CargoDepSpec>,
    pub features: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockPackage {
    pub name: String,
    pub version: String,
    pub source: Option<String>,
    pub checksum: Option<String>,
    pub dependencies: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepCrateNode {
    pub id: String,
    pub name: String,
    pub version: String,
    pub origin: DepOrigin,
    pub src_dir: Option<PathBuf>,
    pub crate_file: Option<PathBuf>,
    pub lock_checksum: Option<String>,
    pub deps: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepCrateAuditRow {
    pub name: String,
    pub version: String,
    pub origin: DepOrigin,
    pub lock_sha256: LockSha256Status,
    pub compiled_or_proven: usize,
    pub censored: usize,
    pub findings_count: usize,
    pub unsafe_or_oob: usize,
    pub status: DepStatus,
    pub contracts_in: usize,
    pub contracts_out: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SupplyChainFinding {
    pub crate_name: String,
    pub file: String,
    pub line: usize,
    pub fn_name: String,
    pub severity: FindingSeverity,
    pub code: String,
    pub detail: String,
    pub fix_hint: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DepGraphReport {
    pub root: String,
    pub cpu: String,
    pub elapsed_ms: f64,
    pub features: Vec<String>,
    pub topo_order: Vec<String>,
    pub rows: Vec<DepCrateAuditRow>,
    pub findings: Vec<SupplyChainFinding>,
    pub exported_contracts: Vec<ExportedFnContract>,
    pub proven_certs: Vec<ProvenCertEntry>,
}

#[derive(Clone, Debug)]
pub struct DepAuditOptions {
    pub features: Vec<String>,
    pub cargo_home: Option<PathBuf>,
    pub cpu: String,
    pub cpu_spec: Option<PathBuf>,
}

impl Default for DepAuditOptions {
    fn default() -> Self {
        Self { features: Vec::new(), cargo_home: None, cpu: String::from("auto"), cpu_spec: None }
    }
}

/// Pure-Rust RFC 6234 SHA-256 block compression with bounded `.get(...)` and masked `& 31` shifts.
pub fn sha256_compress_state(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16usize {
        let base = i.saturating_mul(4);
        let b0 = u32::from(block.get(base).copied().unwrap_or(0));
        let b1 = u32::from(block.get(base + 1).copied().unwrap_or(0));
        let b2 = u32::from(block.get(base + 2).copied().unwrap_or(0));
        let b3 = u32::from(block.get(base + 3).copied().unwrap_or(0));
        if let Some(slot) = w.get_mut(i) {
            *slot = (b0 << (24 & 31)) | (b1 << (16 & 31)) | (b2 << (8 & 31)) | b3;
        }
    }
    for i in 16..64usize {
        let w15 = w.get(i.saturating_sub(15)).copied().unwrap_or(0);
        let w2 = w.get(i.saturating_sub(2)).copied().unwrap_or(0);
        let w16 = w.get(i.saturating_sub(16)).copied().unwrap_or(0);
        let w7 = w.get(i.saturating_sub(7)).copied().unwrap_or(0);
        let s0 = w15.rotate_right(7 & 31) ^ w15.rotate_right(18 & 31) ^ (w15 >> (3 & 31));
        let s1 = w2.rotate_right(17 & 31) ^ w2.rotate_right(19 & 31) ^ (w2 >> (10 & 31));
        if let Some(slot) = w.get_mut(i) {
            *slot = w16.wrapping_add(s0).wrapping_add(w7).wrapping_add(s1);
        }
    }
    let mut a = state.first().copied().unwrap_or(0);
    let mut b = state.get(1).copied().unwrap_or(0);
    let mut c = state.get(2).copied().unwrap_or(0);
    let mut d = state.get(3).copied().unwrap_or(0);
    let mut e = state.get(4).copied().unwrap_or(0);
    let mut f = state.get(5).copied().unwrap_or(0);
    let mut g = state.get(6).copied().unwrap_or(0);
    let mut h = state.get(7).copied().unwrap_or(0);
    for i in 0..64usize {
        let s1 = e.rotate_right(6 & 31) ^ e.rotate_right(11 & 31) ^ e.rotate_right(25 & 31);
        let ch = (e & f) ^ ((!e) & g);
        let ki = SHA256_K.get(i).copied().unwrap_or(0);
        let wi = w.get(i).copied().unwrap_or(0);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(ki).wrapping_add(wi);
        let s0 = a.rotate_right(2 & 31) ^ a.rotate_right(13 & 31) ^ a.rotate_right(22 & 31);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    let adds = [a, b, c, d, e, f, g, h];
    for i in 0..8usize {
        if let Some(st) = state.get_mut(i) {
            *st = st.wrapping_add(adds.get(i).copied().unwrap_or(0));
        }
    }
}

#[must_use]
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut state = SHA256_IV;
    let mut off = 0usize;
    while off + 64 <= data.len() {
        let mut blk = [0u8; 64];
        if let Some(src) = data.get(off..off + 64) {
            blk.copy_from_slice(src);
        }
        sha256_compress_state(&mut state, &blk);
        off += 64;
    }
    let rem = data.len().saturating_sub(off);
    let mut tail = [0u8; 64];
    if let (Some(dst), Some(src)) = (tail.get_mut(..rem), data.get(off..)) {
        dst.copy_from_slice(src);
    }
    if let Some(slot) = tail.get_mut(rem) {
        *slot = 0x80;
    }
    if rem >= 56 {
        sha256_compress_state(&mut state, &tail);
        tail = [0u8; 64];
    }
    let bit_len = (data.len() as u64).saturating_mul(8);
    let len_be = bit_len.to_be_bytes();
    if let Some(dst) = tail.get_mut(56..64) {
        dst.copy_from_slice(&len_be);
    }
    sha256_compress_state(&mut state, &tail);
    let mut out = [0u8; 32];
    for i in 0..8usize {
        let word = state.get(i).copied().unwrap_or(0).to_be_bytes();
        if let Some(dst) = out.get_mut(i * 4..i * 4 + 4) {
            dst.copy_from_slice(&word);
        }
    }
    out
}

#[must_use]
pub fn sha256_hex<B>(data: B) -> String
where
    B: AsRef<[u8]>,
{
    let digest = sha256_bytes(data.as_ref());
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub fn sha256_file_hex(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("read '{}': {e}", path.display()))?;
    Ok(sha256_hex(&bytes))
}

fn strip_toml_comment_len(bytes: &[u8]) -> usize {
    let mut in_dq = 0u8;
    let mut in_sq = 0u8;
    let mut esc = 0u8;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes.get(i).copied().unwrap_or(0);
        if esc != 0 {
            esc = 0;
        } else if in_dq != 0 {
            if b == b'\\' {
                esc = 1;
            } else if b == b'"' {
                in_dq = 0;
            }
        } else if in_sq != 0 {
            if b == b'\'' {
                in_sq = 0;
            }
        } else if b == b'"' {
            in_dq = 1;
        } else if b == b'\'' {
            in_sq = 1;
        } else if b == b'#' {
            return i;
        }
        i += 1;
    }
    bytes.len()
}

fn scan_toml_quoted_end(bytes: &[u8], start: usize) -> usize {
    let quote = bytes.get(start).copied().unwrap_or(0);
    if quote != b'"' && quote != b'\'' {
        return 0;
    }
    let mut i = start.saturating_add(1);
    let mut esc = 0u8;
    while i < bytes.len() {
        let b = bytes.get(i).copied().unwrap_or(0);
        i += 1;
        if esc != 0 {
            esc = 0;
        } else if quote == b'"' && b == b'\\' {
            esc = 1;
        } else if b == quote {
            return i;
        }
    }
    0
}

#[must_use]
pub fn parse_cargo_toml(raw: &str) -> CargoManifest {
    let parse_vals = |src_raw: &str, as_array: bool| -> Vec<String> {
        let mut out = Vec::new();
        let src = if as_array {
            let inner = src_raw.trim().strip_prefix('[').unwrap_or(src_raw).trim();
            inner.strip_suffix(']').unwrap_or(inner)
        } else {
            src_raw.trim()
        };
        let (bytes, mut i) = (src.as_bytes(), 0usize);
        while i < bytes.len() {
            let b = bytes.get(i).copied().unwrap_or(0);
            if b != b'"' && b != b'\'' {
                if !as_array {
                    return out;
                }
                i += 1;
                continue;
            }
            let end = scan_toml_quoted_end(bytes, i);
            if end <= i + 1 {
                if !as_array {
                    return out;
                }
                i += 1;
                continue;
            }
            let body = src.get(i + 1..end - 1).unwrap_or("");
            if b == b'"' && body.contains('\\') {
                let mut s = String::with_capacity(body.len());
                let mut esc = false;
                for ch in body.chars() {
                    if esc {
                        match ch {
                            'n' => s.push('\n'),
                            'r' => s.push('\r'),
                            't' => s.push('\t'),
                            '\\' => s.push('\\'),
                            '"' => s.push('"'),
                            other => s.push(other),
                        }
                        esc = false;
                    } else if ch == '\\' {
                        esc = true;
                    } else {
                        s.push(ch);
                    }
                }
                out.push(s);
            } else {
                out.push(body.to_string());
            }
            i = end;
            if !as_array {
                return out;
            }
        }
        out
    };
    let (mut section, mut kv_lines) = (String::new(), Vec::new());
    let (mut pend_k, mut pend_v, mut brackets) = (String::new(), String::new(), 0i32);
    for raw_line in raw.lines() {
        let cut = strip_toml_comment_len(raw_line.as_bytes());
        let line = raw_line.get(..cut).unwrap_or(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if brackets > 0 {
            pend_v.push(' ');
            pend_v.push_str(line);
            for ch in line.bytes() {
                if ch == b'[' || ch == b'{' { brackets += 1; }
                else if ch == b']' || ch == b'}' { brackets -= 1; }
            }
            if brackets <= 0 {
                kv_lines.push((section.clone(), pend_k.clone(), pend_v.clone()));
                pend_k.clear();
                pend_v.clear();
                brackets = 0;
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.to_string();
            continue;
        }
        if let Some((k, v)) = line.split_once('=') {
            let (ks, vs) = (k.trim().trim_matches('"').to_string(), v.trim().to_string());
            let mut bal = 0i32;
            let (mut in_q, mut esc) = (0u8, false);
            for b in vs.bytes() {
                if esc { esc = false; continue; }
                if in_q != 0 {
                    if in_q == b'"' && b == b'\\' { esc = true; }
                    else if b == in_q { in_q = 0; }
                    continue;
                }
                if b == b'"' || b == b'\'' { in_q = b; }
                else if b == b'[' || b == b'{' { bal += 1; }
                else if b == b']' || b == b'}' { bal -= 1; }
            }
            if bal > 0 {
                pend_k = ks;
                pend_v = vs;
                brackets = bal;
            } else {
                kv_lines.push((section.clone(), ks, vs));
            }
        }
    }
    if !pend_k.is_empty() {
        kv_lines.push((section, pend_k, pend_v));
    }

    let mut m = CargoManifest::default();
    let mut sub_deps: BTreeMap<String, CargoDepSpec> = BTreeMap::new();
    for (sec, k, v) in kv_lines {
        let sec_inner = sec.trim_start_matches('[').trim_end_matches(']').trim();
        let is_normal_dep = sec_inner == "dependencies"
            || (sec_inner.starts_with("target.") && sec_inner.ends_with(".dependencies"));
        let sub_dep = if let Some(rest) = sec_inner.strip_prefix("dependencies.") {
            (!rest.is_empty() && !rest.contains('.')).then_some(rest)
        } else if sec_inner.starts_with("target.") {
            sec_inner
                .split_once(".dependencies.")
                .and_then(|(_, tail)| (!tail.is_empty() && !tail.contains('.')).then_some(tail))
        } else {
            None
        };
        if sec == "[package]" {
            if k == "name" { m.package_name = parse_vals(&v, false).into_iter().next(); }
            else if k == "version" { m.package_version = parse_vals(&v, false).into_iter().next(); }
        } else if sec == "[workspace]" && k == "members" {
            m.workspace_members = parse_vals(&v, true);
        } else if sec == "[features]" {
            m.features.insert(k, parse_vals(&v, true));
        } else if is_normal_dep {
            let mut spec = CargoDepSpec {
                name: k.clone(), package: None, path: None, optional: false,
                default_features: true, features: Vec::new(),
            };
            if v.trim().starts_with('{') {
                let mut tbl = BTreeMap::new();
                let s = v.trim().strip_prefix('{').and_then(|x| x.strip_suffix('}')).unwrap_or("");
                let mut parts = Vec::new();
                let (mut cur, mut depth_b, mut depth_c, mut in_q, mut esc) =
                    (String::new(), 0usize, 0usize, 0u8, false);
                for ch in s.chars() {
                    if esc { cur.push(ch); esc = false; continue; }
                    if in_q != 0 {
                        cur.push(ch);
                        if in_q == b'"' && ch == '\\' { esc = true; }
                        else if ch as u32 == u32::from(in_q) { in_q = 0; }
                        continue;
                    }
                    match ch {
                        '"' => { in_q = b'"'; cur.push(ch); }
                        '\'' => { in_q = b'\''; cur.push(ch); }
                        '[' => { depth_b += 1; cur.push(ch); }
                        ']' => { depth_b = depth_b.saturating_sub(1); cur.push(ch); }
                        '{' => { depth_c += 1; cur.push(ch); }
                        '}' => { depth_c = depth_c.saturating_sub(1); cur.push(ch); }
                        ',' if depth_b == 0 && depth_c == 0 => {
                            parts.push(cur.trim().to_string());
                            cur.clear();
                        }
                        _ => cur.push(ch),
                    }
                }
                if !cur.trim().is_empty() {
                    parts.push(cur.trim().to_string());
                }
                for part in parts {
                    if let Some((pk, pv)) = part.split_once('=') {
                        tbl.insert(pk.trim().trim_matches('"').to_string(), pv.trim().to_string());
                    }
                }
                spec.package = tbl.get("package").and_then(|s| parse_vals(s, false).into_iter().next());
                spec.path = tbl.get("path").and_then(|s| parse_vals(s, false).into_iter().next());
                spec.optional = tbl.get("optional").is_some_and(|s| s.trim() == "true");
                if let Some(df) = tbl.get("default-features") {
                    spec.default_features = df.trim() != "false";
                }
                if let Some(fs) = tbl.get("features") {
                    spec.features = parse_vals(fs, true);
                }
            }
            sub_deps.insert(k, spec);
        } else if let Some(dep_name) = sub_dep {
            let entry = sub_deps.entry(dep_name.to_string()).or_insert_with(|| CargoDepSpec {
                name: dep_name.to_string(), package: None, path: None, optional: false,
                default_features: true, features: Vec::new(),
            });
            match k.as_str() {
                "package" => entry.package = parse_vals(&v, false).into_iter().next(),
                "path" => entry.path = parse_vals(&v, false).into_iter().next(),
                "optional" => entry.optional = v.trim() == "true",
                "default-features" => entry.default_features = v.trim() != "false",
                "features" => entry.features = parse_vals(&v, true),
                _ => {}
            }
        }
    }
    m.deps = sub_deps.into_values().collect();
    m
}

#[must_use]
pub fn parse_cargo_lock(raw: &str) -> Vec<LockPackage> {
    let unquote_lock = |s: &str| -> Option<String> {
        let t = s.trim();
        let end = scan_toml_quoted_end(t.as_bytes(), 0);
        (end > 1).then(|| t.get(1..end - 1).unwrap_or("").to_string())
    };
    let parse_lock_arr = |s: &str| -> Vec<String> {
        let mut out = Vec::new();
        let (bytes, mut i) = (s.as_bytes(), 0usize);
        while i < bytes.len() {
            let end = scan_toml_quoted_end(bytes, i);
            if end > i + 1 {
                if let Some(item) = s.get(i + 1..end - 1) {
                    out.push(item.to_string());
                }
                i = end;
            } else {
                i += 1;
            }
        }
        out
    };
    let mut pkgs = Vec::new();
    let mut cur: Option<LockPackage> = None;
    let mut in_deps = false;
    let mut dep_buf = String::new();
    for raw_line in raw.lines() {
        let cut = strip_toml_comment_len(raw_line.as_bytes());
        let line = raw_line.get(..cut).unwrap_or(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if in_deps {
            dep_buf.push(' ');
            dep_buf.push_str(line);
            if line.contains(']') {
                if let Some(p) = cur.as_mut() {
                    p.dependencies = parse_lock_arr(&dep_buf);
                }
                dep_buf.clear();
                in_deps = false;
            }
            continue;
        }
        if line == "[[package]]" {
            if let Some(p) = cur.take() {
                pkgs.push(p);
            }
            cur = Some(LockPackage::default());
            continue;
        }
        let Some(p) = cur.as_mut() else { continue; };
        let Some((k, v)) = line.split_once('=') else { continue; };
        let (ks, vs) = (k.trim(), v.trim());
        match ks {
            "name" => { if let Some(s) = unquote_lock(vs) { p.name = s; } }
            "version" => { if let Some(s) = unquote_lock(vs) { p.version = s; } }
            "source" => p.source = unquote_lock(vs),
            "checksum" => p.checksum = unquote_lock(vs),
            "dependencies" => {
                if vs.contains(']') {
                    p.dependencies = parse_lock_arr(vs);
                } else {
                    dep_buf.clear();
                    dep_buf.push_str(vs);
                    in_deps = true;
                }
            }
            _ => {}
        }
    }
    if let Some(p) = cur {
        pkgs.push(p);
    }
    pkgs
}

/// Resolve the active Cargo dependency DAG from `Cargo.toml` + `Cargo.lock` without subprocesses.
pub fn resolve_dep_graph(
    target: &Path,
    opts: &DepAuditOptions,
) -> Result<(Vec<DepCrateNode>, Vec<String>), String> {
    let split_lock_dep_spec: for<'a> fn(&'a str) -> (&'a str, Option<&'a str>, Option<&'a str>) =
        |spec| {
            let mut it = spec.split_whitespace();
            let name = it.next().unwrap_or("");
            let t2 = it.next();
            let t3 = it.next();
            let (ver, raw_src) = match t2 {
                Some(s) if s.starts_with('(') => (None, Some(s)),
                Some(v) => (Some(v), t3),
                None => (None, None),
            };
            let src = raw_src.map(|s| s.trim_start_matches('(').trim_end_matches(')'));
            (name, ver, src)
        };
    let list_subdirs = |dir: &Path| -> Vec<PathBuf> {
        let Ok(rd) = fs::read_dir(dir) else { return Vec::new(); };
        let mut out: Vec<PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        out.sort();
        out
    };

    let root_dir = if target.is_file() {
        target.parent().unwrap_or(target).to_path_buf()
    } else {
        target.to_path_buf()
    };
    let manifest_path = root_dir.join("Cargo.toml");
    let manifest_raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read '{}': {e}", manifest_path.display()))?;
    let root_manifest = parse_cargo_toml(&manifest_raw);
    let mut lock_found = None;
    let mut cur_dir = Some(root_dir.as_path());
    for _ in 0..8usize {
        let Some(d) = cur_dir else { break; };
        let cand = d.join("Cargo.lock");
        if cand.is_file() {
            lock_found = Some(cand);
            break;
        }
        cur_dir = d.parent();
    }
    let lock_path = lock_found.ok_or_else(|| {
        format!("missing Cargo.lock for '{}'; run `cargo generate-lockfile`", root_dir.display())
    })?;
    let lock_raw = fs::read_to_string(&lock_path)
        .map_err(|e| format!("read '{}': {e}", lock_path.display()))?;
    let lock_pkgs = parse_cargo_lock(&lock_raw);
    if lock_pkgs.is_empty() {
        return Err(format!("corrupt Cargo.lock '{}': no [[package]] entries", lock_path.display()));
    }
    for p in &lock_pkgs {
        if p.name.trim().is_empty() || p.version.trim().is_empty() {
            return Err(format!(
                "corrupt Cargo.lock '{}': package entry missing name or version",
                lock_path.display()
            ));
        }
        if let Some(cs) = &p.checksum {
            let t = cs.trim();
            if t.len() != 64 || !t.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!(
                    "corrupt Cargo.lock '{}': invalid SHA-256 checksum for {}@{}",
                    lock_path.display(), p.name, p.version
                ));
            }
        } else if p.source.as_deref().is_some_and(|s| s.starts_with("registry+")) {
            return Err(format!(
                "corrupt Cargo.lock '{}': registry package {}@{} missing checksum",
                lock_path.display(), p.name, p.version
            ));
        }
    }
    let mut by_name: BTreeMap<String, Vec<&LockPackage>> = BTreeMap::new();
    for p in &lock_pkgs {
        by_name.entry(p.name.clone()).or_default().push(p);
    }
    let resolve_lock_pkg =
        |name: &str, ver: Option<&str>, src: Option<&str>| -> Result<Option<&LockPackage>, String> {
            let Some(list) = by_name.get(name) else {
                return Ok(None);
            };
            if let Some(v) = ver {
                let mut matched = list.iter().copied().filter(|p| {
                    p.version == v
                        && match src {
                            Some(s) => p.source.as_deref() == Some(s),
                            None => true,
                        }
                });
                let Some(first) = matched.next() else {
                    return Ok(None);
                };
                if matched.next().is_some() {
                    return Err(format!(
                        "ambiguous dependency '{name} {v}' in Cargo.lock '{}': multiple sources match",
                        lock_path.display()
                    ));
                }
                return Ok(Some(first));
            }
            if list.len() > 1 {
                let vers: Vec<&str> = list.iter().map(|p| p.version.as_str()).collect();
                return Err(format!(
                    "ambiguous bare dependency '{name}' in Cargo.lock '{}': {} locked versions ({}); version suffix required",
                    lock_path.display(),
                    list.len(),
                    vers.join(", ")
                ));
            }
            Ok(list.first().copied())
        };
    let cargo_home = if let Some(p) = opts.cargo_home.as_deref() {
        Some(p.to_path_buf())
    } else if let Some(ch) = env::var("CARGO_HOME").ok().filter(|s| !s.trim().is_empty()) {
        Some(PathBuf::from(ch))
    } else {
        env::var("HOME").ok().map(|h| PathBuf::from(h).join(".cargo"))
    };
    let reg_src_dirs = cargo_home
        .as_ref()
        .map_or_else(Vec::new, |h| list_subdirs(&h.join("registry").join("src")));
    let reg_cache_dirs = cargo_home
        .as_ref()
        .map_or_else(Vec::new, |h| list_subdirs(&h.join("registry").join("cache")));

    let mut root_dirs = Vec::new();
    if root_manifest.package_name.is_some() {
        root_dirs.push(root_dir.clone());
    } else if !root_manifest.workspace_members.is_empty() {
        for mem in &root_manifest.workspace_members {
            let md = root_dir.join(mem);
            if md.join("Cargo.toml").is_file() {
                root_dirs.push(md);
            }
        }
    } else {
        return Err(format!("'{}' has neither [package] nor [workspace] members", manifest_path.display()));
    }

    let mut nodes: BTreeMap<String, DepCrateNode> = BTreeMap::new();
    let mut lock_queue: Vec<(String, String, Option<String>)> = Vec::new();
    let mut path_queue: Vec<(PathBuf, DepOrigin)> = root_dirs
        .into_iter()
        .map(|d| (d, DepOrigin::Root))
        .collect();
    let mut visited_paths = BTreeSet::new();

    while let Some((crate_dir, origin)) = path_queue.pop() {
        let canon = fs::canonicalize(&crate_dir).unwrap_or_else(|_| crate_dir.clone());
        if !visited_paths.insert(canon.clone()) {
            continue;
        }
        let m_path = crate_dir.join("Cargo.toml");
        let m_raw = fs::read_to_string(&m_path)
            .map_err(|e| format!("read '{}': {e}", m_path.display()))?;
        let m = parse_cargo_toml(&m_raw);
        let name = m.package_name.clone().unwrap_or_else(|| {
            crate_dir.file_name().and_then(|s| s.to_str()).unwrap_or("crate").to_string()
        });
        let ver = m.package_version.clone().unwrap_or_else(|| String::from("0.0.0"));
        let Some(lock_matches) = by_name.get(&name) else {
            return Err(format!(
                "stale Cargo.lock '{}': package '{name}' missing from lockfile",
                lock_path.display()
            ));
        };
        if let Some(ref explicit_ver) = m.package_version {
            if !lock_matches.iter().any(|p| p.version == *explicit_ver) {
                return Err(format!(
                    "stale Cargo.lock '{}': manifest {name}@{explicit_ver} does not match lockfile",
                    lock_path.display()
                ));
            }
        }
        let id = format!("{name}@{ver}");
        let src_cand = crate_dir.join("src");
        let src_dir = if src_cand.is_dir() { Some(src_cand) } else { Some(crate_dir.clone()) };
        let mut feat_seeds: Vec<String> = opts.features.iter().filter(|s| !s.is_empty()).cloned().collect();
        if m.features.contains_key("default") {
            feat_seeds.push(String::from("default"));
        }
        let mut feat_visited = BTreeSet::new();
        let mut active_opts = BTreeSet::new();
        let opt_names: BTreeSet<&str> = m
            .deps
            .iter()
            .filter(|d| d.optional)
            .map(|d| d.name.as_str())
            .collect();
        while let Some(feat) = feat_seeds.pop() {
            if !feat_visited.insert(feat.clone()) {
                continue;
            }
            if opt_names.contains(feat.as_str()) {
                active_opts.insert(feat.clone());
            }
            if let Some(items) = m.features.get(&feat) {
                for item in items {
                    if let Some(dep) = item.strip_prefix("dep:") {
                        active_opts.insert(dep.to_string());
                    } else if let Some((lhs, _)) = item.split_once('/') {
                        if !lhs.ends_with('?') {
                            active_opts.insert(lhs.to_string());
                        }
                    } else {
                        if opt_names.contains(item.as_str()) {
                            active_opts.insert(item.clone());
                        }
                        if m.features.contains_key(item) {
                            feat_seeds.push(item.clone());
                        }
                    }
                }
            }
        }
        let has_non_opt = m.deps.iter().any(|d| !d.optional);
        let include_locked_opts = opts.features.is_empty() && !has_non_opt && active_opts.is_empty();
        let mut root_lock_deps: BTreeMap<String, Vec<(Option<String>, Option<String>)>> =
            BTreeMap::new();
        if let Some(lp) = resolve_lock_pkg(&name, m.package_version.as_deref(), None)? {
            for s in &lp.dependencies {
                let (dn, dv, ds) = split_lock_dep_spec(s);
                root_lock_deps
                    .entry(dn.to_string())
                    .or_default()
                    .push((dv.map(str::to_string), ds.map(str::to_string)));
            }
        }

        let mut dep_ids = Vec::new();
        for dep in &m.deps {
            let pkg_nm = dep.package.as_deref().unwrap_or(dep.name.as_str());
            if pkg_nm == name {
                continue;
            }
            if dep.optional && !active_opts.contains(&dep.name) {
                if !(include_locked_opts && root_lock_deps.contains_key(pkg_nm)) {
                    continue;
                }
            }
            if let Some(rel) = &dep.path {
                let dep_dir = crate_dir.join(rel);
                let dm_path = dep_dir.join("Cargo.toml");
                if !dm_path.is_file() {
                    return Err(format!(
                        "missing path dependency manifest '{}'",
                        dm_path.display()
                    ));
                }
                let dm_raw = fs::read_to_string(&dm_path)
                    .map_err(|e| format!("read '{}': {e}", dm_path.display()))?;
                let dm = parse_cargo_toml(&dm_raw);
                let dn = dm.package_name.unwrap_or_else(|| pkg_nm.to_string());
                let dv = dm.package_version.unwrap_or_else(|| String::from("0.0.0"));
                let did = format!("{dn}@{dv}");
                if did != id {
                    dep_ids.push(did);
                }
                path_queue.push((dep_dir, DepOrigin::WorkspacePath));
                continue;
            }
            let default_spec = [(None, None)];
            let specs: &[(Option<String>, Option<String>)] = root_lock_deps
                .get(pkg_nm)
                .filter(|v| !v.is_empty())
                .map_or(&default_spec, Vec::as_slice);
            for (vh, sh) in specs {
                let Some(lp) = resolve_lock_pkg(pkg_nm, vh.as_deref(), sh.as_deref())? else {
                    return Err(format!(
                        "stale Cargo.lock '{}': active dependency '{pkg_nm}' of '{name}' not in lockfile",
                        lock_path.display()
                    ));
                };
                let did = format!("{}@{}", lp.name, lp.version);
                if did != id {
                    dep_ids.push(did);
                    lock_queue.push((lp.name.clone(), lp.version.clone(), lp.source.clone()));
                }
            }
        }
        dep_ids.sort();
        dep_ids.dedup();
        nodes.insert(
            id.clone(),
            DepCrateNode {
                id,
                name,
                version: ver,
                origin,
                src_dir,
                crate_file: None,
                lock_checksum: None,
                deps: dep_ids,
            },
        );
    }

    while let Some((nm, vr, src)) = lock_queue.pop() {
        let id = format!("{nm}@{vr}");
        if nodes.contains_key(&id) {
            continue;
        }
        let Some(lp) = resolve_lock_pkg(&nm, Some(&vr), src.as_deref())? else {
            continue;
        };
        let folder = format!("{}-{}", lp.name, lp.version);
        let src_dir = reg_src_dirs.iter().find_map(|base| {
            let cand = base.join(&folder);
            cand.is_dir().then(|| {
                let s = cand.join("src");
                if s.is_dir() { s } else { cand }
            })
        });
        let fname = format!("{}-{}.crate", lp.name, lp.version);
        let crate_file = reg_cache_dirs.iter().find_map(|base| {
            let cand = base.join(&fname);
            cand.is_file().then_some(cand)
        });
        let origin = if src_dir.is_some() {
            DepOrigin::RegistryCached
        } else {
            DepOrigin::RegistryUncached
        };
        let mut dep_ids = Vec::new();
        for dspec in &lp.dependencies {
            let (dn, dv, ds) = split_lock_dep_spec(dspec);
            if let Some(child) = resolve_lock_pkg(dn, dv, ds)? {
                let cid = format!("{}@{}", child.name, child.version);
                if cid != id {
                    if !nodes.contains_key(&cid) {
                        lock_queue.push((
                            child.name.clone(),
                            child.version.clone(),
                            child.source.clone(),
                        ));
                    }
                    dep_ids.push(cid);
                }
            }
        }
        dep_ids.sort();
        dep_ids.dedup();
        nodes.insert(
            id.clone(),
            DepCrateNode {
                id,
                name: lp.name.clone(),
                version: lp.version.clone(),
                origin,
                src_dir,
                crate_file,
                lock_checksum: lp.checksum.clone(),
                deps: dep_ids,
            },
        );
    }

    let node_list: Vec<DepCrateNode> = nodes.into_values().collect();
    let order = kahn_topo_sort(&node_list)?;
    Ok((node_list, order))
}

/// Deterministic bottom-up Kahn topological sort: `\forall (u, v) \in E` (`v` depends on `u`),
/// `pos[u] < pos[v]`. Rejects cycles fail-closed with `Err`.
pub fn kahn_topo_sort(nodes: &[DepCrateNode]) -> Result<Vec<String>, String> {
    let valid: BTreeSet<&str> = nodes.iter().map(|n| n.id.as_str()).collect();
    let mut in_deg: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for n in nodes {
        in_deg.insert(n.id.clone(), 0);
        dependents.entry(n.id.clone()).or_default();
    }
    for n in nodes {
        let mut seen = BTreeSet::new();
        for dep in &n.deps {
            if !valid.contains(dep.as_str()) || !seen.insert(dep.as_str()) {
                continue;
            }
            if let Some(d) = in_deg.get_mut(&n.id) {
                *d += 1;
            }
            dependents.entry(dep.clone()).or_default().push(n.id.clone());
        }
    }
    let mut ready: BTreeSet<String> = in_deg
        .iter()
        .filter(|(_, &deg)| deg == 0)
        .map(|(id, _)| id.clone())
        .collect();
    let mut order = Vec::with_capacity(nodes.len());
    while let Some(u) = ready.pop_first() {
        order.push(u.clone());
        if let Some(vs) = dependents.get(&u) {
            for v in vs {
                if let Some(deg) = in_deg.get_mut(v) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(v.clone());
                    }
                }
            }
        }
    }
    if order.len() != nodes.len() {
        let cyc: Vec<String> = in_deg
            .into_iter()
            .filter(|(_, d)| *d > 0)
            .map(|(id, _)| id)
            .collect();
        return Err(format!("dependency cycle detected: {}", cyc.join(", ")));
    }
    Ok(order)
}

/// Fail-closed check that a certificate's file path belongs to the specific crate (never matches
/// bare filenames like `lib.rs` across sibling crates).
#[must_use]
pub fn cert_belongs_to_crate(cert_file: &str, crate_name: &str, src_dir: &Path) -> bool {
    let trimmed = cert_file.trim();
    if trimmed.is_empty() || (!trimmed.contains('/') && !trimmed.contains('\\')) {
        return false;
    }
    let cert_p = Path::new(trimmed);
    if cert_p.starts_with(src_dir) {
        return true;
    }
    if let Ok(canon) = fs::canonicalize(src_dir) {
        if cert_p.starts_with(&canon) {
            return true;
        }
    }
    trimmed.starts_with(&format!("{crate_name}/"))
}

/// Filter proven certificates strictly to those emitted for `crate_name` / `src_dir`.
#[must_use]
pub fn filter_certs_for_crate(
    certs: &[ProvenCertEntry],
    crate_name: &str,
    src_dir: &Path,
) -> Vec<ProvenCertEntry> {
    certs
        .iter()
        .filter(|c| cert_belongs_to_crate(&c.file, crate_name, src_dir))
        .cloned()
        .collect()
}

struct SingleCrateAudit {
    sha_status: LockSha256Status,
    proven: usize,
    censored: usize,
    unsafe_or_oob: usize,
    findings: Vec<SupplyChainFinding>,
    certs: Vec<ProvenCertEntry>,
    io_err: bool,
}

/// Resolve and audit the full Cargo dependency DAG bottom-up from leaves to root.
pub fn audit_dep_graph(target: &Path, opts: &DepAuditOptions) -> Result<DepGraphReport, String> {
    let t0 = Instant::now();
    let (cpu_prof, all_profs) = resolve_cpu_profile(&opts.cpu, opts.cpu_spec.as_deref())
        .map_err(|e| format!("cpu profile error: {e}"))?;
    let (nodes, topo_order) = resolve_dep_graph(target, opts)?;
    let by_id: BTreeMap<String, &DepCrateNode> = nodes.iter().map(|n| (n.id.clone(), n)).collect();
    let ordered_nodes: Vec<&DepCrateNode> = topo_order
        .iter()
        .filter_map(|id| by_id.get(id).copied())
        .collect();
    let audited = crate::common::parallel_map_indexed(&ordered_nodes, |_, node| {
        let rel_display = |base: &Path, full: &str| -> String {
            let p = Path::new(full);
            if let Ok(rel) = p.strip_prefix(base) {
                return rel.display().to_string();
            }
            p.file_name()
                .and_then(|s| s.to_str())
                .map_or_else(|| full.to_string(), str::to_string)
        };
        let mut findings = Vec::new();
        let sha_status = match (&node.origin, &node.crate_file, &node.lock_checksum) {
            (DepOrigin::Root | DepOrigin::WorkspacePath, _, _) => LockSha256Status::Local,
            (_, Some(cf), Some(expected)) => match sha256_file_hex(cf) {
                Ok(actual) if actual.eq_ignore_ascii_case(expected.trim()) => LockSha256Status::Verified,
                Ok(actual) => {
                    findings.push(SupplyChainFinding {
                        crate_name: node.name.clone(),
                        file: String::from("Cargo.lock"),
                        line: 1,
                        fn_name: String::from("<checksum>"),
                        severity: FindingSeverity::High,
                        code: String::from("SUPPLY-CHAIN-SHA256"),
                        detail: format!(
                            "tarball SHA-256 mismatch: expected {}.. got {}..",
                            &expected[..expected.len().min(12)],
                            &actual[..actual.len().min(12)]
                        ),
                        fix_hint: String::from("re-fetch .crate tarball and verify Cargo.lock integrity"),
                    });
                    LockSha256Status::Mismatch
                }
                Err(e) => {
                    findings.push(SupplyChainFinding {
                        crate_name: node.name.clone(),
                        file: cf.display().to_string(),
                        line: 1,
                        fn_name: String::from("<checksum>"),
                        severity: FindingSeverity::High,
                        code: String::from("SUPPLY-CHAIN-IO"),
                        detail: e,
                        fix_hint: String::from("verify readable .crate archive in CARGO_HOME/registry/cache"),
                    });
                    LockSha256Status::Mismatch
                }
            },
            _ => LockSha256Status::NoTarball,
        };

        let Some(src_dir) = &node.src_dir else {
            return SingleCrateAudit {
                sha_status, proven: 0, censored: 0, unsafe_or_oob: 0,
                findings, certs: Vec::new(), io_err: false,
            };
        };

        let all_files = match load_crate_sources(src_dir, &[], false) {
            Ok(f) => f,
            Err(e) => {
                findings.push(SupplyChainFinding {
                    crate_name: node.name.clone(),
                    file: src_dir.display().to_string(),
                    line: 1,
                    fn_name: String::from("<crate>"),
                    severity: FindingSeverity::High,
                    code: String::from("IO-ERR"),
                    detail: e.to_string(),
                    fix_hint: String::from("verify crate source directory is readable"),
                });
                return SingleCrateAudit {
                    sha_status, proven: 0, censored: 0, unsafe_or_oob: 0,
                    findings, certs: Vec::new(), io_err: true,
                };
            }
        };

        let lint_opts = LintOptions { exclude_cfg_test: true, audit_external: false };
        let mut unsafe_or_oob = 0usize;
        for (path, txt) in &all_files {
            let lr = scan_rust_source_with_opts(path, txt, lint_opts);
            for lf in lr.findings {
                let is_safety = matches!(
                    lf.kind,
                    LintKind::UnsafeBlock
                        | LintKind::RawPtrProvenance
                        | LintKind::Transmute
                        | LintKind::UncheckedIndex
                        | LintKind::UninitAccess
                        | LintKind::ShiftOverflow
                        | LintKind::DivByZero
                        | LintKind::NegLitUsizeCast
                );
                if lf.severity == Severity::Error && is_safety {
                    unsafe_or_oob += 1;
                    let hint = match lf.kind {
                        LintKind::UnsafeBlock => "encapsulate or eliminate unsafe block with safe slice/checked API",
                        LintKind::RawPtrProvenance => "replace raw pointer provenance cast with safe slice borrow",
                        LintKind::Transmute => "replace transmute with from_ne_bytes/to_ne_bytes or safe conversion",
                        LintKind::UncheckedIndex => "replace get_unchecked with bounds-checked .get(...) or proven slice",
                        LintKind::UninitAccess => "initialize buffer elements before exposing length or reading",
                        LintKind::ShiftOverflow => "mask shift amount to operand width - 1 or widen LHS before shifting",
                        LintKind::DivByZero => "guard divisor != 0 before / or %",
                        LintKind::NegLitUsizeCast => "use explicit unsigned constant instead of negative usize cast",
                        _ => "fix safety lint violation",
                    };
                    findings.push(SupplyChainFinding {
                        crate_name: node.name.clone(),
                        file: rel_display(src_dir, &lf.file),
                        line: lf.line.max(1),
                        fn_name: String::from("<crate>"),
                        severity: FindingSeverity::High,
                        code: format!("{:?}", lf.kind),
                        detail: if lf.snippet.trim().is_empty() {
                            format!("{:?}", lf.kind)
                        } else {
                            lf.snippet
                        },
                        fix_hint: hint.to_string(),
                    });
                }
            }
        }

        let files: Vec<(String, String)> = all_files
            .into_iter()
            .filter(|(p, _)| !Path::new(p).components().any(|c| c.as_os_str() == "tests"))
            .collect();
        let (all_toks, total_lines, col) = collect_crate_items(&files, true);
        let pre = PreloadedCrate { all_toks, total_lines, col };
        let popts = PerfOptions { exclude_cfg_test: true };
        let cat_r = catalyze_preloaded(&files, &pre.all_toks, pre.total_lines, &pre.col, &cpu_prof, popts);
        let perf_r = analyze_preloaded(&files, &pre, &cpu_prof, &all_profs);
        for pf in perf_r.findings {
            if pf.severity == PerfSeverity::High {
                findings.push(SupplyChainFinding {
                    crate_name: node.name.clone(),
                    file: rel_display(src_dir, &pf.file),
                    line: pf.line.max(1),
                    fn_name: if pf.fn_name.trim().is_empty() { String::from("<fn>") } else { pf.fn_name },
                    severity: FindingSeverity::High,
                    code: pf.rule.code().to_string(),
                    detail: pf.detail,
                    fix_hint: pf.fix,
                });
            }
        }
        let canon_base = fs::canonicalize(src_dir).unwrap_or_else(|_| src_dir.to_path_buf());
        let certs: Vec<ProvenCertEntry> = cat_r
            .proven_cert_rows
            .into_iter()
            .map(|(file, fn_name, line, weight)| {
                let rel = rel_display(src_dir, &file);
                let out = canon_base.join(&rel).display().to_string();
                let scoped = if out.is_empty() || !out.contains('/') {
                    format!("{}/{rel}", node.name)
                } else {
                    out
                };
                ProvenCertEntry { file: scoped, fn_name, line, weight }
            })
            .collect();
        SingleCrateAudit {
            sha_status,
            proven: cat_r.proven_fns,
            censored: cat_r.censored_hot_loops,
            unsafe_or_oob,
            findings,
            certs,
            io_err: false,
        }
    });

    let mut rows = Vec::with_capacity(ordered_nodes.len());
    let mut all_findings = Vec::new();
    let mut exported_contracts = Vec::new();
    let mut proven_certs = Vec::new();
    let mut contracts_by_id: BTreeMap<String, usize> = BTreeMap::new();

    for (node, res) in ordered_nodes.into_iter().zip(audited) {
        let contracts_in: usize = node
            .deps
            .iter()
            .filter_map(|did| contracts_by_id.get(did))
            .copied()
            .sum();
        let contracts_out = res.certs.len();
        contracts_by_id.insert(node.id.clone(), contracts_out);
        for pc in &res.certs {
            exported_contracts.push(ExportedFnContract {
                crate_name: node.name.clone(),
                file: pc.file.clone(),
                fn_name: pc.fn_name.clone(),
                line: pc.line,
                weight: pc.weight,
            });
            proven_certs.push(pc.clone());
        }
        let status = if res.sha_status == LockSha256Status::Mismatch {
            DepStatus::Tampered
        } else if res.io_err {
            DepStatus::Error
        } else if node.origin == DepOrigin::RegistryUncached || node.src_dir.is_none() {
            DepStatus::Uncached
        } else if !res.findings.is_empty() {
            DepStatus::Findings
        } else {
            DepStatus::Clean
        };
        let findings_count = res.findings.len();
        all_findings.extend(res.findings);
        rows.push(DepCrateAuditRow {
            name: node.name.clone(),
            version: node.version.clone(),
            origin: node.origin,
            lock_sha256: res.sha_status,
            compiled_or_proven: res.proven,
            censored: res.censored,
            findings_count,
            unsafe_or_oob: res.unsafe_or_oob,
            status,
            contracts_in,
            contracts_out,
        });
    }

    all_findings.sort_by(|a, b| {
        let a_sha = u8::from(a.code != "SUPPLY-CHAIN-SHA256");
        let b_sha = u8::from(b.code != "SUPPLY-CHAIN-SHA256");
        a_sha
            .cmp(&b_sha)
            .then_with(|| a.code.cmp(&b.code))
            .then_with(|| a.crate_name.cmp(&b.crate_name))
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });

    Ok(DepGraphReport {
        root: target.display().to_string(),
        cpu: cpu_prof.name,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0,
        features: opts.features.clone(),
        topo_order,
        rows,
        findings: all_findings,
        exported_contracts,
        proven_certs,
    })
}

#[must_use]
pub fn dep_graph_exit_code(rep: &DepGraphReport) -> i32 {
    let fail = rep
        .rows
        .iter()
        .any(|r| matches!(r.status, DepStatus::Tampered | DepStatus::Error));
    i32::from(fail)
}

impl DepGraphReport {
    #[must_use]
    pub fn to_markdown(&self) -> String {
        let push_md_cell = |dst: &mut String, raw: &str, fallback: &str| {
            let src = if raw.trim().is_empty() { fallback } else { raw };
            for ch in src.chars() {
                match ch {
                    '|' => dst.push_str("\\|"),
                    '\\' => dst.push_str("\\\\"),
                    '\n' | '\r' | '\t' => dst.push(' '),
                    c if c.is_ascii() && (c as u32) >= 0x20 => dst.push(c),
                    _ => dst.push('?'),
                }
            }
        };
        let mut md = String::with_capacity(1024);
        let verified = self.rows.iter().filter(|r| r.lock_sha256 == LockSha256Status::Verified).count();
        let proven_tot: usize = self.rows.iter().map(|r| r.compiled_or_proven).sum();
        let censored_tot: usize = self.rows.iter().map(|r| r.censored).sum();
        let tampered = self.rows.iter().filter(|r| r.status == DepStatus::Tampered).count();
        let uncached = self.rows.iter().filter(|r| r.status == DepStatus::Uncached).count();

        md.push_str("# zero-check Dependency Graph Audit\n\n");
        md.push_str(
            "| Root | CPU | Elapsed_ms | Crates | Verified_SHA256 | Proven_Total | \
             Censored_Total | Findings | Tampered | Uncached |\n\
             | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n| ",
        );
        push_md_cell(&mut md, &self.root, "<root>");
        md.push_str(" | ");
        push_md_cell(&mut md, &self.cpu, "auto");
        let _ = writeln!(
            md,
            " | {:.3} | {} | {} | {} | {} | {} | {} | {} |",
            self.elapsed_ms, self.rows.len(), verified, proven_tot, censored_tot,
            self.findings.len(), tampered, uncached
        );

        md.push_str(
            "\n## Dependency Graph\n\n\
             | Crate | Version | Origin | Lock_SHA256 | Compiled_or_Proven | Censored | \
             Findings | Unsafe_or_OOB | Status |\n\
             | :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- |\n",
        );
        for r in &self.rows {
            md.push_str("| ");
            push_md_cell(&mut md, &r.name, "<crate>");
            md.push_str(" | ");
            push_md_cell(&mut md, &r.version, "0.0.0");
            let _ = writeln!(
                md,
                " | {} | {} | {} | {} | {} | {} | {} |",
                r.origin.as_str(),
                r.lock_sha256.as_str(),
                r.compiled_or_proven,
                r.censored,
                r.findings_count,
                r.unsafe_or_oob,
                r.status.as_str()
            );
        }

        if !self.findings.is_empty() {
            md.push_str(
                "\n## Supply-Chain Findings\n\n\
                 | Severity | Code | Location | Fn | Detail | Fix |\n\
                 | :--- | :--- | :--- | :--- | :--- | :--- |\n",
            );
            for f in self.findings.iter().take(64) {
                let _ = write!(md, "| {} | ", f.severity.as_str());
                push_md_cell(&mut md, &f.code, "FINDING");
                md.push_str(" | ");
                let loc = format!("{}/{}:{}", f.crate_name, f.file, f.line.max(1));
                push_md_cell(&mut md, &loc, "<crate>/src:1");
                md.push_str(" | ");
                push_md_cell(&mut md, &f.fn_name, "<crate>");
                md.push_str(" | ");
                push_md_cell(&mut md, &f.detail, "supply-chain finding");
                md.push_str(" | ");
                push_md_cell(&mut md, &f.fix_hint, "inspect and remediate finding");
                md.push_str(" |\n");
            }
        }

        if !self.proven_certs.is_empty() {
            md.push_str(
                "\n## Proven Certificates\n\n\
                 | File | Fn | Line | Weight |\n\
                 | :--- | :--- | ---: | ---: |\n",
            );
            for pc in &self.proven_certs {
                md.push_str("| ");
                push_md_cell(&mut md, &pc.file, "<src>");
                md.push_str(" | ");
                push_md_cell(&mut md, &pc.fn_name, "<fn>");
                let _ = writeln!(md, " | {} | {} |", pc.line.max(1), pc.weight.max(1));
            }
        }
        md
    }

    #[must_use]
    pub fn to_json(&self) -> String {
        let push_json_str = |dst: &mut String, text: &str| {
            dst.push('"');
            for ch in text.chars() {
                match ch {
                    '"' => dst.push_str("\\\""),
                    '\\' => dst.push_str("\\\\"),
                    '\n' => dst.push_str("\\n"),
                    '\r' => dst.push_str("\\r"),
                    '\t' => dst.push_str("\\t"),
                    c if c.is_ascii() && (c as u32) >= 0x20 => dst.push(c),
                    _ => dst.push('?'),
                }
            }
            dst.push('"');
        };
        let mut s = String::with_capacity(1024);
        s.push_str("{\"schema\":");
        push_json_str(&mut s, DEP_GRAPH_SCHEMA_V1);
        s.push_str(",\"root\":");
        push_json_str(&mut s, &self.root);
        s.push_str(",\"cpu\":");
        push_json_str(&mut s, &self.cpu);
        let _ = write!(s, ",\"elapsed_ms\":{:.3},\"topo_order\":[", self.elapsed_ms);
        for (i, id) in self.topo_order.iter().enumerate() {
            if i > 0 { s.push(','); }
            push_json_str(&mut s, id);
        }
        s.push_str("],\"crates\":[");
        for (i, r) in self.rows.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str("{\"crate\":");
            push_json_str(&mut s, &r.name);
            s.push_str(",\"version\":");
            push_json_str(&mut s, &r.version);
            s.push_str(",\"origin\":");
            push_json_str(&mut s, r.origin.as_str());
            s.push_str(",\"lock_sha256\":");
            push_json_str(&mut s, r.lock_sha256.as_str());
            let _ = write!(
                s,
                ",\"compiled_or_proven\":{},\"censored\":{},\"findings\":{},\"unsafe_or_oob\":{},\"status\":",
                r.compiled_or_proven, r.censored, r.findings_count, r.unsafe_or_oob
            );
            push_json_str(&mut s, r.status.as_str());
            s.push('}');
        }
        s.push_str("],\"findings\":[");
        for (i, f) in self.findings.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str("{\"severity\":");
            push_json_str(&mut s, f.severity.as_str());
            s.push_str(",\"code\":");
            push_json_str(&mut s, &f.code);
            s.push_str(",\"crate\":");
            push_json_str(&mut s, &f.crate_name);
            s.push_str(",\"file\":");
            push_json_str(&mut s, &f.file);
            let _ = write!(s, ",\"line\":{},\"fn_name\":", f.line);
            push_json_str(&mut s, &f.fn_name);
            s.push_str(",\"detail\":");
            push_json_str(&mut s, &f.detail);
            s.push_str(",\"fix_hint\":");
            push_json_str(&mut s, &f.fix_hint);
            s.push('}');
        }
        s.push_str("],\"proven_certs\":[");
        for (i, pc) in self.proven_certs.iter().enumerate() {
            if i > 0 { s.push(','); }
            s.push_str("{\"file\":");
            push_json_str(&mut s, &pc.file);
            s.push_str(",\"fn_name\":");
            push_json_str(&mut s, &pc.fn_name);
            let _ = write!(s, ",\"line\":{},\"weight\":{}}}", pc.line, pc.weight);
        }
        s.push_str("]}\n");
        s
    }
}

/// Parse `# zero-check Dependency Graph Audit` Markdown back into `DepGraphReport` (fail-closed on blank cells).
pub fn parse_dep_graph_markdown(raw: &str) -> Result<DepGraphReport, String> {
    if !raw.is_ascii() {
        return Err(String::from("dependency audit Markdown must be pure 7-bit ASCII"));
    }
    let (mut saw_title, mut sec) = (false, "");
    let (mut root, mut cpu, mut elapsed_ms) = (String::new(), String::new(), 0.0f64);
    let (mut rows, mut findings, mut certs) = (Vec::new(), Vec::new(), Vec::new());
    for (idx, line) in raw.lines().enumerate() {
        let tr = line.trim();
        if tr.is_empty() { continue; }
        if tr == "# zero-check Dependency Graph Audit" {
            saw_title = true;
            sec = "summary";
            continue;
        }
        if tr == "## Dependency Graph" { sec = "deps"; continue; }
        if tr == "## Supply-Chain Findings" { sec = "findings"; continue; }
        if tr == "## Proven Certificates" { sec = "certs"; continue; }
        if tr.starts_with('#') { sec = ""; continue; }
        let Some(inner) = tr.strip_prefix('|').and_then(|s| s.strip_suffix('|')) else {
            continue;
        };
        let (mut cells, mut cur, mut esc) = (Vec::new(), String::new(), false);
        for ch in inner.chars() {
            if esc {
                cur.push(ch);
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '|' {
                cells.push(cur.trim().to_string());
                cur.clear();
            } else {
                cur.push(ch);
            }
        }
        if esc { cur.push('\\'); }
        cells.push(cur.trim().to_string());
        if !cells.is_empty()
            && cells.iter().all(|c| !c.is_empty() && c.bytes().all(|b| b == b'-' || b == b':'))
        {
            continue;
        }
        if cells.iter().any(|c| c.is_empty()) {
            return Err(format!("blank Markdown cell at line {}", idx + 1));
        }
        match sec {
            "summary" if cells.len() == 10 && cells[0] != "Root" => {
                root = cells[0].clone();
                cpu = cells[1].clone();
                elapsed_ms = cells[2].parse::<f64>().map_err(|_| format!("bad elapsed_ms at line {}", idx + 1))?;
            }
            "deps" if cells.len() == 9 && cells[0] != "Crate" => {
                let origin = DEP_ORIGIN_ALL
                    .iter()
                    .find_map(|(v, l)| (*l == cells[2]).then_some(*v))
                    .ok_or_else(|| format!("bad Origin '{}' at line {}", cells[2], idx + 1))?;
                let sha = LOCK_SHA256_ALL
                    .iter()
                    .find_map(|(v, l)| (*l == cells[3]).then_some(*v))
                    .ok_or_else(|| format!("bad Lock_SHA256 '{}' at line {}", cells[3], idx + 1))?;
                let status = DEP_STATUS_ALL
                    .iter()
                    .find_map(|(v, l)| (*l == cells[8]).then_some(*v))
                    .ok_or_else(|| format!("bad Status '{}' at line {}", cells[8], idx + 1))?;
                let p_usize = |s: &str| {
                    s.parse::<usize>().map_err(|_| format!("bad int '{s}' at line {}", idx + 1))
                };
                rows.push(DepCrateAuditRow {
                    name: cells[0].clone(),
                    version: cells[1].clone(),
                    origin,
                    lock_sha256: sha,
                    compiled_or_proven: p_usize(&cells[4])?,
                    censored: p_usize(&cells[5])?,
                    findings_count: p_usize(&cells[6])?,
                    unsafe_or_oob: p_usize(&cells[7])?,
                    status,
                    contracts_in: 0,
                    contracts_out: 0,
                });
            }
            "findings" if cells.len() == 6 && cells[0] != "Severity" => {
                let sev = match cells[0].as_str() {
                    "HIGH" => FindingSeverity::High,
                    "MEDIUM" => FindingSeverity::Medium,
                    _ => FindingSeverity::Low,
                };
                let (loc_path, ln_s) = cells[2].rsplit_once(':').unwrap_or((cells[2].as_str(), "1"));
                let (cr, fl) = loc_path.split_once('/').unwrap_or(("<crate>", loc_path));
                let line_no = ln_s.parse::<usize>().unwrap_or(1);
                findings.push(SupplyChainFinding {
                    crate_name: cr.to_string(),
                    file: fl.to_string(),
                    line: line_no,
                    fn_name: cells[3].clone(),
                    severity: sev,
                    code: cells[1].clone(),
                    detail: cells[4].clone(),
                    fix_hint: cells[5].clone(),
                });
            }
            "certs" if cells.len() == 4 && cells[0] != "File" => {
                let line_no = cells[2].parse::<usize>().map_err(|_| format!("bad Line at line {}", idx + 1))?;
                let weight = cells[3].parse::<u64>().map_err(|_| format!("bad Weight at line {}", idx + 1))?;
                certs.push(ProvenCertEntry {
                    file: cells[0].clone(),
                    fn_name: cells[1].clone(),
                    line: line_no,
                    weight,
                });
            }
            _ => {}
        }
    }
    if !saw_title {
        return Err(String::from("missing '# zero-check Dependency Graph Audit' header"));
    }
    let topo_order = rows.iter().map(|r| format!("{}@{}", r.name, r.version)).collect();
    Ok(DepGraphReport {
        root,
        cpu,
        elapsed_ms,
        features: Vec::new(),
        topo_order,
        rows,
        findings,
        exported_contracts: Vec::new(),
        proven_certs: certs,
    })
}
