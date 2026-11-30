use std::collections::BTreeMap;
use std::{fs, path::{Path, PathBuf}};
use crate::abstract_eval::VerifyError;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] pub struct LintOptions { pub exclude_cfg_test: bool, pub audit_external: bool }
impl LintOptions { #[must_use] pub const fn external_audit() -> Self { Self { exclude_cfg_test: true, audit_external: true } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum Severity { Error, Warning }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintKind { UnsafeBlock, RawPtrProvenance, Transmute, UncheckedIndex, UninitAccess, ClampCall, AllowAttr, ExpectAttr, UnfinishedMacro, ShiftOverflow, DivByZero, NonAscii, UnguardedIndex, UnusedProp, PanicCall, NegLitUsizeCast }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct LintFinding { pub file: String, pub line: usize, pub col: usize, pub severity: Severity, pub kind: LintKind, pub snippet: String }
#[derive(Clone, Debug, Default)] pub struct LintReport { pub files_scanned: usize, pub lines_scanned: usize, pub bytes_scanned: usize, pub elapsed_us: u64, pub findings: Vec<LintFinding> }
impl LintReport {
    #[must_use] pub fn error_count(&self) -> usize { self.findings.iter().filter(|f| f.severity == Severity::Error).count() }
    #[must_use] pub fn warning_count(&self) -> usize { self.findings.iter().filter(|f| f.severity == Severity::Warning).count() }
    #[must_use] pub fn is_clean(&self) -> bool { self.error_count() == 0 }
}
#[inline] fn is_ident_byte(b: u8) -> bool { b.is_ascii_alphanumeric() || b == b'_' }
#[inline] fn utf8_char_width(b: &[u8], i: usize) -> usize {
    let Some(&b0) = b.get(i) else { return 0; };
    let w = if b0 < 0x80 { 1 } else if (b0 & 0xE0) == 0xC0 { 2 } else if (b0 & 0xF0) == 0xE0 { 3 } else if (b0 & 0xF8) == 0xF0 { 4 } else { 0 };
    if w > 0 && b.get(i + 1..i + w).is_some_and(|tail| tail.iter().all(|&c| (c & 0xC0) == 0x80)) { w } else { 0 } }
fn find_any4_x16(src: &[u8; 16], needles: &[u8; 4], out: &mut [u32; 1]) {
    let (n0, n1, n2, n3, mut mask) = (needles[0], needles[1], needles[2], needles[3], 0u32);
    for j in 0..16 {
        let b = src[j];
        let hit = b == n0 || b == n1 || b == n2 || b == n3;
        mask = if hit { mask | (1u32 << j) } else { mask };
    }
    out[0] = mask;
}
/// Replace comments, string literals, raw strings, and char literals with spaces, preserving `\n`.
fn mask_rust_source(bytes: &[u8]) -> Vec<u8> {
    let (n, mut out, mut i) = (bytes.len(), bytes.to_vec(), 0usize);
    while i < n {
        if i + 16 <= n {
            let chunk: &[u8; 16] = bytes[i..i + 16].try_into().unwrap_or(&[0u8; 16]);
            let mut hit = [0u32; 1];
            find_any4_x16(chunk, &[47, 34, 39, 114], &mut hit);
            let skip = if hit[0] == 0 { 16 } else { hit[0].trailing_zeros() as usize };
            if skip > 0 { i += skip; continue; }
        }
        if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i + 16 <= n {
                let sc: &[u8; 16] = bytes[i..i + 16].try_into().unwrap_or(&[0u8; 16]);
                let mut nl = [0u32; 1];
                find_any4_x16(sc, &[10, 10, 10, 10], &mut nl);
                let step = if nl[0] == 0 { 16 } else { nl[0].trailing_zeros() as usize };
                out[i..i + step].fill(b' ');
                i += step;
                if step < 16 { break; }
            }
            while i < n && bytes[i] != b'\n' { out[i] = b' '; i += 1; }
        }
        else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut depth = 1usize; out[i] = b' '; out[i + 1] = b' '; i += 2;
            while i < n && depth > 0 {
                if i + 16 <= n {
                    let sc: &[u8; 16] = bytes[i..i + 16].try_into().unwrap_or(&[0u8; 16]);
                    let mut bm = [0u32; 1];
                    find_any4_x16(sc, &[47, 42, 10, 10], &mut bm);
                    let step = if bm[0] == 0 { 16 } else { bm[0].trailing_zeros() as usize };
                    if step > 0 { out[i..i + step].fill(b' '); i += step; continue; }
                }
                if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' { depth += 1; out[i] = b' '; out[i + 1] = b' '; i += 2; }
                else if i + 1 < n && bytes[i] == b'*' && bytes[i + 1] == b'/' { depth -= 1; out[i] = b' '; out[i + 1] = b' '; i += 2; }
                else { if bytes[i] != b'\n' { out[i] = b' '; } i += 1; } }
        } else if bytes[i] == b'r' && (i == 0 || !is_ident_byte(bytes[i - 1]) || (matches!(bytes[i - 1], b'b' | b'c') && (i < 2 || !is_ident_byte(bytes[i - 2])))) {
            let mut j = i + 1; while j < n && bytes[j] == b'#' { j += 1; }
            if j < n && bytes[j] == b'"' {
                let hashes = j - (i + 1); for s in &mut out[i..=j] { *s = b' '; } i = j + 1;
                while i < n {
                    if bytes[i] != b'\n' { out[i] = b' '; }
                    if bytes[i] == b'"' && i + hashes < n && bytes[i + 1..=i + hashes].iter().all(|&c| c == b'#') { for s in &mut out[i + 1..=i + hashes] { *s = b' '; } i += hashes + 1; break; }
                    i += 1; }
            } else { i += 1; }
        } else if bytes[i] == b'"' {
            out[i] = b' '; i += 1;
            while i < n {
                if i + 16 <= n {
                    let sc: &[u8; 16] = bytes[i..i + 16].try_into().unwrap_or(&[0u8; 16]);
                    let mut sm = [0u32; 1];
                    find_any4_x16(sc, &[34, 92, 10, 10], &mut sm);
                    let step = if sm[0] == 0 { 16 } else { sm[0].trailing_zeros() as usize };
                    if step > 0 { out[i..i + step].fill(b' '); i += step; continue; }
                }
                if bytes[i] == b'\\' && i + 1 < n { out[i] = b' '; if bytes[i + 1] != b'\n' { out[i + 1] = b' '; } i += 2; }
                else { let end = bytes[i] == b'"'; if bytes[i] != b'\n' { out[i] = b' '; } i += 1; if end { break; } }
            }
        } else if bytes[i] == b'\'' {
            if i + 1 < n && bytes[i + 1] == b'\\' {
                out[i] = b' '; out[i + 1] = b' '; i += 2; if i < n && bytes[i] != b'\n' { out[i] = b' '; i += 1; }
                while i < n && bytes[i] != b'\'' && bytes[i] != b'\n' { out[i] = b' '; i += 1; }
                if i < n && bytes[i] == b'\'' { out[i] = b' '; i += 1; }
            } else if i + 1 < n && bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' {
                let w = utf8_char_width(bytes, i + 1);
                if w > 0 && i + 1 + w < n && bytes[i + 1 + w] == b'\'' {
                    for s in &mut out[i..=i + 1 + w] { *s = b' '; }
                    i += w + 2;
                } else { i += 1; }
            } else { i += 1; }
        } else { i += 1; } }
    out }
fn prev_non_ws(b: &[u8], mut i: usize) -> Option<(usize, u8)> {
    i = i.min(b.len());
    while i > 0 { i -= 1; if let Some(&c) = b.get(i).filter(|c| !c.is_ascii_whitespace()) { return Some((i, c)); } }
    None
}
fn next_non_ws(b: &[u8], mut i: usize) -> Option<(usize, u8)> {
    while let Some(&c) = b.get(i) { if !c.is_ascii_whitespace() { return Some((i, c)); } i += 1; }
    None
}
fn is_attr_prefix(b: &[u8], ident_start: usize) -> bool {
    let Some((lb, b'[')) = prev_non_ws(b, ident_start) else { return false; };
    match prev_non_ws(b, lb) { Some((_, b'#')) => true, Some((bang, b'!')) => matches!(prev_non_ws(b, bang), Some((_, b'#'))), _ => false } }
/// Scan a single Rust source string in a single linear pass with explicit mode options.
#[must_use]
pub fn scan_rust_source_with_opts(file: &str, src: &str, opts: LintOptions) -> LintReport {
    let has_ident_tok = |line: &str, tok: &str| -> bool {
        let mut r = line;
        while let Some(p) = r.find(tok) {
            let a = &r[p + tok.len()..];
            if (p == 0 || !is_ident_byte(r.as_bytes()[p - 1]))
                && !a.as_bytes().first().is_some_and(|&c| is_ident_byte(c))
            {
                return true;
            }
            r = a;
        }
        false
    };
    let parse_int_type_width = |ty: &str| -> Option<u64> {
        let n = ty.bytes().take_while(|&c| is_ident_byte(c)).count();
        if ty.as_bytes().get(n) == Some(&b':') {
            return None;
        }
        match &ty[..n] {
            "u128" | "i128" => Some(128),
            "u64" | "i64" | "usize" | "isize" => Some(64),
            "u32" | "i32" => Some(32),
            "u16" | "i16" => Some(16),
            "u8" | "i8" => Some(8),
            _ => None,
        }
    };
    let ident_width_in_line = |l: &str, tok: &str, is_index: bool| -> Option<u64> {
        let mut r = l;
        while let Some(p) = r.find(tok) {
            let a = &r[p + tok.len()..];
            if (p == 0 || !is_ident_byte(r.as_bytes()[p - 1]))
                && !a.as_bytes().first().is_some_and(|&c| is_ident_byte(c))
            {
                if let Some(ac) = a.trim_start().strip_prefix(':').filter(|s| !s.starts_with(':')) {
                    let mut ty = ac
                        .trim_start()
                        .trim_start_matches('&')
                        .trim_start()
                        .trim_start_matches("mut")
                        .trim_start();
                    if is_index {
                        ty = ty.trim_start_matches('[').trim_start();
                    }
                    if let Some(w) = parse_int_type_width(ty) {
                        return Some(w);
                    }
                }
            }
            r = a;
        }
        None
    };
    let ident_width_in = |lines: &[&str], tok: &str, is_index: bool| -> Option<u64> {
        for &l in lines.iter().rev() {
            if let Some(w) = ident_width_in_line(l, tok, is_index) {
                return Some(w);
            }
        }
        None
    };
    let field_width_in = |lines: &[&str], tok: &str, is_index: bool| -> Option<u64> {
        let mut best: Option<u64> = None;
        for &l in lines {
            if let Some(w) = ident_width_in_line(l, tok, is_index) {
                best = Some(best.map_or(w, |b| b.max(w)));
            }
        }
        best
    };
    let ident_has_128_binding = |lines: &[&str], tok: &str| -> bool {
        let has128 = |s: &str| s.contains("u128") || s.contains("i128");
        for (idx, &l) in lines.iter().enumerate() {
            if !has_ident_tok(l, tok) {
                continue;
            }
            if has128(l) {
                return true;
            }
            if l.contains("let ") {
                let hi = (idx + 3).min(lines.len());
                if lines[idx..hi].iter().any(|&nl| has128(nl)) {
                    return true;
                }
                if let Some((_, rhs)) = l.split_once('=') {
                    let (rb, rn, mut ri) = (rhs.as_bytes(), rhs.len(), 0usize);
                    while ri < rn {
                        if rb[ri].is_ascii_alphabetic() || rb[ri] == b'_' {
                            let rs = ri;
                            while ri < rn && is_ident_byte(rb[ri]) {
                                ri += 1;
                            }
                            if ident_width_in(&lines[..idx], &rhs[rs..ri], false) == Some(128) {
                                return true;
                            }
                        } else {
                            ri += 1;
                        }
                    }
                }
            }
        }
        false
    };
    let line_has_128_context = |mlines: &[&str], fn_scope: &[&str], line_idx: usize, fn_s: usize| -> bool {
        let has128 = |s: &str| s.contains("u128") || s.contains("i128");
        let ml = mlines[line_idx];
        if has128(ml) {
            return true;
        }
        let fn_hdr_end = (fn_s + 4).min(line_idx + 1).min(mlines.len());
        if mlines[fn_s..fn_hdr_end].iter().any(|&l| l.contains("->") && has128(l)) {
            return true;
        }
        let (b, n, mut i) = (ml.as_bytes(), ml.len(), 0usize);
        while i < n {
            if b[i].is_ascii_alphabetic() || b[i] == b'_' {
                let s = i;
                while i < n && is_ident_byte(b[i]) {
                    i += 1;
                }
                let id = &ml[s..i];
                let is_fld = matches!(prev_non_ws(b, s), Some((_, b'.')));
                if ident_width_in(fn_scope, id, false) == Some(128)
                    || (is_fld && field_width_in(mlines, id, false) == Some(128))
                    || ident_has_128_binding(fn_scope, id)
                {
                    return true;
                }
            } else {
                i += 1;
            }
        }
        false
    };
    let lhs_bit_width = |mlines: &[&str], line_idx: usize, op_col: usize| -> u64 {
        let b = mlines[line_idx].as_bytes();
        let Some((mut end, mut last)) = prev_non_ws(b, op_col) else { return 64; };
        let mut is_index = false;
        if last == b']' {
            is_index = true;
            let (mut d, mut p) = (1usize, end);
            while p > 0 && d > 0 {
                p -= 1;
                if b[p] == b']' { d += 1; } else if b[p] == b'[' { d -= 1; }
            }
            let Some((ne, nl)) = prev_non_ws(b, p) else { return 64; };
            end = ne;
            last = nl;
        }
        let mut fn_s = line_idx;
        while fn_s > 0 && line_idx - fn_s < 80 && !mlines[fn_s].contains("fn ") {
            fn_s -= 1;
        }
        let fn_scope = &mlines[fn_s..=line_idx];
        let has128 = |s: &str| s.contains("u128") || s.contains("i128");
        let ws = [
            ("u128", 128), ("i128", 128), ("u64", 64), ("i64", 64), ("usize", 64), ("isize", 64),
            ("u32", 32), ("i32", 32), ("u16", 16), ("i16", 16), ("u8", 8), ("i8", 8),
        ];
        if last == b')' {
            let mut paren_w = None;
            let (mut depth, mut p) = (1usize, end);
            while p > 0 && depth > 0 {
                p -= 1;
                if b[p] == b')' { depth += 1; } else if b[p] == b'(' { depth -= 1; }
            }
            if depth == 0 && !matches!(prev_non_ws(b, p), Some((_, ch)) if is_ident_byte(ch)) {
                let mut inner = mlines[line_idx][p + 1..end].trim();
                while inner.starts_with('(') && inner.ends_with(')') {
                    let ib = inner.as_bytes();
                    let (mut d, mut match_end) = (0usize, false);
                    for (idx, &ch) in ib.iter().enumerate() {
                        if ch == b'(' {
                            d += 1;
                        } else if ch == b')' {
                            d = d.saturating_sub(1);
                            if d == 0 {
                                match_end = idx + 1 == ib.len();
                                break;
                            }
                        }
                    }
                    if !match_end { break; }
                    inner = inner[1..inner.len() - 1].trim();
                }
                for (s, w) in ws {
                    if let Some(before) = inner.strip_suffix(s) {
                        if let Some(pre) = before.trim_end().strip_suffix("as") {
                            if pre.is_empty() || !is_ident_byte(pre.as_bytes()[pre.len() - 1]) {
                                paren_w = Some(w);
                                break;
                            }
                        }
                    }
                }
            }
            if let Some(w) = paren_w {
                return w;
            }
            let p_slice = &mlines[line_idx][..=end];
            return if has128(p_slice) || line_has_128_context(mlines, fn_scope, line_idx, fn_s) { 128 } else { 64 };
        }
        let mut start = end + 1;
        while start > 0 && is_ident_byte(b[start - 1]) {
            start -= 1;
        }
        if start > end { return 64; }
        if matches!(prev_non_ws(b, start), Some((_, b'$'))) {
            return 128;
        }
        let tok = &mlines[line_idx][start..=end];
        let tb = tok.as_bytes();
        let is_num = tb.first().is_some_and(|&c| {
            c.is_ascii_digit() || (c == b'-' && tb.get(1).is_some_and(|&d| d.is_ascii_digit()))
        });
        if is_num {
            for (s, w) in ws {
                if tok.ends_with(s) { return w; }
            }
            return if line_has_128_context(mlines, fn_scope, line_idx, fn_s) { 128 } else { 64 };
        }
        if matches!(prev_non_ws(b, start), Some((_, b'.'))) {
            if let Some(w) = field_width_in(mlines, tok, is_index) { return w; }
            return if line_has_128_context(mlines, fn_scope, line_idx, fn_s) { 128 } else { 64 };
        }
        if let Some(w) = ident_width_in(fn_scope, tok, is_index) { return w; }
        if ident_has_128_binding(fn_scope, tok) { 128 } else { 64 }
    };
    let is_reserved_initialized_set_len = |mlines: &[&str], line_idx: usize, start: usize| -> bool {
        let b = mlines[line_idx].as_bytes();
        let Some((dot_pos, b'.')) = prev_non_ws(b, start) else { return false; };
        let Some((recv_end, rc)) = prev_non_ws(b, dot_pos) else { return false; };
        if !is_ident_byte(rc) { return false; }
        let mut recv_start = recv_end + 1;
        while recv_start > 0 && is_ident_byte(b[recv_start - 1]) { recv_start -= 1; }
        let recv = &mlines[line_idx][recv_start..=recv_end];
        if recv.is_empty() { return false; }
        let mut fn_s = line_idx;
        while fn_s > 0 && line_idx - fn_s < 80 && !mlines[fn_s].contains("fn ") { fn_s -= 1; }
        let mut res_idx = None;
        for idx in fn_s..line_idx {
            let l = mlines[idx];
            if has_ident_tok(l, recv)
                && (l.contains(".reserve(") || l.contains(".reserve_exact(") || l.contains("with_capacity("))
            {
                res_idx = Some(idx);
            }
        }
        let Some(r_idx) = res_idx else { return false; };
        let is_write = |s: &str| {
            s.contains(".write(") || s.contains("::write(") || s.contains("copy_nonoverlapping(")
                || s.contains("write_bytes(") || s.contains(".fill(")
        };
        mlines[r_idx..line_idx].iter().any(|&l| is_write(l)) || is_write(&mlines[line_idx][..start])
    };
    let is_neg_lit_unsigned_cast = |ml: &str, as_start: usize, as_end: usize| -> bool {
        let b = ml.as_bytes();
        let Some((ts, tc)) = next_non_ws(b, as_end) else { return false; };
        if !tc.is_ascii_alphabetic() { return false; }
        let mut te = ts;
        while te < b.len() && is_ident_byte(b[te]) { te += 1; }
        if !matches!(&ml[ts..te], "usize" | "u64") { return false; }
        let Some((mut p, mut ch)) = prev_non_ws(b, as_start) else { return false; };
        let mut parens = 0usize;
        while ch == b')' {
            parens += 1;
            let Some((np, nc)) = prev_non_ws(b, p) else { return false; };
            p = np;
            ch = nc;
        }
        if !is_ident_byte(ch) { return false; }
        let mut ls = p;
        while ls > 0 && is_ident_byte(b[ls - 1]) { ls -= 1; }
        if !b[ls].is_ascii_digit() || matches!(prev_non_ws(b, ls), Some((_, b'.'))) { return false; }
        let mut body = &ml[ls..=p];
        for suf in ["isize", "i128", "i64", "i32", "i16", "i8"] {
            if let Some(s) = body.strip_suffix(suf) { body = s; break; }
        }
        let (is_hex, digits) = if let Some(d) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
            (true, d)
        } else {
            (false, body.strip_prefix("0b").or_else(|| body.strip_prefix("0B")).or_else(|| body.strip_prefix("0o")).or_else(|| body.strip_prefix("0O")).unwrap_or(body))
        };
        let ok_d = |c: u8| if is_hex { c.is_ascii_hexdigit() } else { c.is_ascii_digit() };
        if digits.is_empty() || !digits.bytes().all(|c| ok_d(c) || c == b'_') || !digits.bytes().any(|c| ok_d(c) && c != b'0') {
            return false;
        }
        let Some((mut anchor, b'-')) = prev_non_ws(b, ls) else { return false; };
        for _ in 0..parens {
            let Some((lp, b'(')) = prev_non_ws(b, anchor) else { return false; };
            anchor = lp;
        }
        let Some((q, qc)) = prev_non_ws(b, anchor) else { return true; };
        if matches!(qc, b')' | b']') { return false; }
        if is_ident_byte(qc) {
            let mut ws_i = q;
            while ws_i > 0 && is_ident_byte(b[ws_i - 1]) { ws_i -= 1; }
            return matches!(&ml[ws_i..=q], "return" | "else" | "in" | "match" | "if" | "while" | "break");
        }
        true
    };

    #[cfg(not(miri))] let t0 = std::time::Instant::now();
    let masked_bytes = mask_rust_source(src.as_bytes());
    let masked = String::from_utf8_lossy(&masked_bytes);
    let (raw_lines, mlines): (Vec<&str>, Vec<&str>) = (src.lines().collect(), masked.lines().collect());
    let mut test_lines = vec![false; mlines.len()];
    {
        let (mut pending, mut depth, mut delim) = (false, 0usize, 0usize);
        for (slot, &ml) in test_lines.iter_mut().zip(&mlines) {
            if depth == 0 && (ml.contains("#[test]") || (ml.contains('#') && (ml.contains("cfg(test)") || ml.contains("cfg(kani)") || ml.contains("cfg(all(test")))) {
                pending = true;
            }
            if pending || depth > 0 { *slot = true; }
            for &c in ml.as_bytes() {
                if depth > 0 {
                    if c == b'{' { depth += 1; } else if c == b'}' { depth -= 1; }
                } else if pending {
                    match c {
                        b'(' | b'[' => delim += 1,
                        b')' | b']' => delim = delim.saturating_sub(1),
                        b'{' if delim == 0 => { depth = 1; pending = false; }
                        b';' if delim == 0 => pending = false,
                        _ => {}
                    }
                }
            }
        }
    }
    let skip_tests = opts.exclude_cfg_test || opts.audit_external;
    let mut out = Vec::new();
    let mut push = |line: usize, col: usize, severity: Severity, kind: LintKind, raw: &str| {
        if opts.audit_external && !matches!(kind, LintKind::ShiftOverflow | LintKind::DivByZero | LintKind::NegLitUsizeCast) {
            return;
        }
        out.push(LintFinding {
            file: file.to_string(),
            line,
            col: col + 1,
            severity,
            kind,
            snippet: raw.trim().chars().take(96).collect(),
        });
    };
    for (line_idx, &raw) in raw_lines.iter().enumerate().take(mlines.len()) {
        if skip_tests && test_lines[line_idx] {
            continue;
        }
        let line_no = line_idx + 1;
        if let Some(col) = raw.as_bytes().iter().position(|&c| c >= 0x80) {
            push(line_no, col, Severity::Error, LintKind::NonAscii, raw);
        }
        let (ml, b, n, mut i) = (mlines[line_idx], mlines[line_idx].as_bytes(), mlines[line_idx].len(), 0usize);
        let in_test = test_lines.get(line_idx).copied().unwrap_or(false);
        while i < n {
            if b[i].is_ascii_alphabetic() || b[i] == b'_' {
                let start = i;
                while i < n && is_ident_byte(b[i]) { i += 1; }
                let (tok, end) = (&ml[start..i], i);
                match tok {
                    "unsafe" if matches!(next_non_ws(b, end), Some((_, b'{' | b'f' | b'i' | b't' | b'e'))) => push(line_no, start, Severity::Error, LintKind::UnsafeBlock, raw),
                    "transmute" | "transmute_copy" => push(line_no, start, Severity::Error, LintKind::Transmute, raw),
                    "from_raw_parts" | "from_raw_parts_mut" | "addr_of_mut" | "drop_in_place" | "from_raw" => push(line_no, start, Severity::Error, LintKind::RawPtrProvenance, raw),
                    "read" | "write" | "copy" | "copy_nonoverlapping" if ml[..start].trim_end().ends_with("ptr::") => push(line_no, start, Severity::Error, LintKind::RawPtrProvenance, raw),
                    "get_unchecked" | "get_unchecked_mut" => push(line_no, start, Severity::Error, LintKind::UncheckedIndex, raw),
                    "assume_init" | "assume_init_read" | "assume_init_ref" | "assume_init_mut" | "uninitialized" => push(line_no, start, Severity::Error, LintKind::UninitAccess, raw),
                    "set_len" if !is_reserved_initialized_set_len(&mlines, line_idx, start) => push(line_no, start, Severity::Error, LintKind::UninitAccess, raw),
                    "clamp" if (matches!(prev_non_ws(b, start), Some((_, b'.'))) || matches!(prev_non_ws(b, start), Some((c, b':')) if matches!(prev_non_ws(b, c), Some((_, b':'))))) && matches!(next_non_ws(b, end), Some((_, b'('))) => push(line_no, start, Severity::Error, LintKind::ClampCall, raw),
                    "allow" if is_attr_prefix(b, start) && matches!(next_non_ws(b, end), Some((_, b'('))) => push(line_no, start, Severity::Error, LintKind::AllowAttr, raw),
                    "expect" if is_attr_prefix(b, start) && matches!(next_non_ws(b, end), Some((_, b'('))) => push(line_no, start, Severity::Error, LintKind::ExpectAttr, raw),
                    "unwrap" | "expect" if !in_test && matches!(prev_non_ws(b, start), Some((_, b'.'))) && matches!(next_non_ws(b, end), Some((_, b'('))) => push(line_no, start, Severity::Warning, LintKind::PanicCall, raw),
                    "panic" | "unreachable" if !in_test && matches!(next_non_ws(b, end), Some((bang, b'!')) if matches!(next_non_ws(b, bang + 1), Some((_, b'(')))) => push(line_no, start, Severity::Warning, LintKind::PanicCall, raw),
                    "todo" | "unimplemented" if matches!(next_non_ws(b, end), Some((bang, b'!')) if matches!(next_non_ws(b, bang + 1), Some((_, b'(')))) => push(line_no, start, Severity::Error, LintKind::UnfinishedMacro, raw),
                    "as" => {
                        if let Some((star, b'*')) = next_non_ws(b, end) {
                            let rest = ml[star + 1..].trim_start();
                            if rest.starts_with("const") || rest.starts_with("mut") { push(line_no, start, Severity::Error, LintKind::RawPtrProvenance, raw); }
                        } else if is_neg_lit_unsigned_cast(ml, start, end) {
                            push(line_no, start, Severity::Error, LintKind::NegLitUsizeCast, raw);
                        }
                    }
                    _ => {
                        let kw = matches!(tok, "let" | "const" | "static" | "type" | "struct" | "enum" | "fn" | "pub" | "mut" | "return" | "if" | "else" | "match" | "in" | "where" | "as" | "vec" | "Some" | "Ok" | "Err");
                        if !in_test && end < b.len() && b[end] == b'[' && !kw {
                            if let Some(rel) = ml[end + 1..].find(']') {
                                let inner = ml[end + 1..end + 1 + rel].trim();
                                let wrap_idx = inner.contains("wrapping_sub(") && !inner.contains('&') && !inner.contains('%');
                                let simple = inner.is_empty() || inner.contains(';') || inner.contains("..") || inner.contains('&') || inner.contains('%') || inner.bytes().all(|c| c.is_ascii_digit() || c == b'_') || inner.bytes().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'_');
                                let guarded = mlines[line_idx.saturating_sub(15)..=line_idx].iter().any(|l| l.contains(".len()") || l.contains("assert") || l.contains("0..") || l.contains(".get(") || l.contains(".min(") || l.contains("if ") || l.contains("while "));
                                if wrap_idx || (!simple && !guarded) { push(line_no, start, Severity::Warning, LintKind::UnguardedIndex, raw); }
                            }
                        }
                    }
                }
            } else if i + 1 < n && ((b[i] == b'<' && b[i + 1] == b'<') || (b[i] == b'>' && b[i + 1] == b'>')) {
                let op_col = i;
                i += 2 + usize::from(i + 2 < n && b[i + 2] == b'=');
                if let Some((d0, c)) = next_non_ws(b, i) {
                    if c.is_ascii_digit() {
                        let mut d1 = d0;
                        while d1 < n && b[d1].is_ascii_digit() { d1 += 1; }
                        if (d1 == n || !matches!(b[d1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O' | b'.'))
                            && ml[d0..d1].parse::<u64>().is_ok_and(|sh| sh >= lhs_bit_width(&mlines, line_idx, op_col))
                        {
                            push(line_no, op_col, Severity::Error, LintKind::ShiftOverflow, raw);
                        }
                    }
                }
            } else if b[i] == b'/' || b[i] == b'%' {
                let op_col = i;
                i += 1 + usize::from(i + 1 < n && b[i + 1] == b'=');
                if let Some((z, b'0')) = next_non_ws(b, i) {
                    if match b.get(z + 1).copied() { None | Some(b'i' | b'u') => true, Some(c) => !c.is_ascii_alphanumeric() && c != b'_' && c != b'.' } {
                        push(line_no, op_col, Severity::Error, LintKind::DivByZero, raw);
                    }
                }
            } else {
                i += 1;
            }
        }
    }
    if !opts.audit_external {
        let (mut stats, mut decls) = (BTreeMap::<&str, (usize, usize)>::new(), Vec::new());
        for (line_idx, &ml) in mlines.iter().enumerate() {
            if test_lines.get(line_idx).copied().unwrap_or(false) || !ml.contains('_') { continue; }
            let (b, n, mut i, mut prev2, mut prev1) = (ml.as_bytes(), ml.len(), 0usize, "", "");
            while i < n {
                if b[i].is_ascii_alphabetic() || b[i] == b'_' {
                    let s = i;
                    while i < n && is_ident_byte(b[i]) { i += 1; }
                    let tok = &ml[s..i];
                    if tok.len() > 1 && tok.starts_with('_') && !tok.starts_with("__") {
                        let e = stats.entry(tok).or_insert((0, 0));
                        e.0 += 1;
                        if prev1 == "let" || (prev1 == "mut" && prev2 == "let") {
                            e.1 += 1;
                            decls.push((line_idx, s, tok));
                        }
                    }
                    prev2 = prev1;
                    prev1 = tok;
                } else {
                    if !b[i].is_ascii_whitespace() { prev2 = ""; prev1 = ""; }
                    i += 1;
                }
            }
        }
        for (line_idx, col, tok) in decls {
            if stats.get(tok).is_some_and(|&(tot, dec)| tot <= dec) {
                push(line_idx + 1, col, Severity::Warning, LintKind::UnusedProp, raw_lines[line_idx]);
            }
        }
    }
    #[cfg(not(miri))] let elapsed_us = t0.elapsed().as_micros() as u64;
    #[cfg(miri)] let elapsed_us = 0u64;
    LintReport { files_scanned: 1, lines_scanned: raw_lines.len(), bytes_scanned: src.len(), elapsed_us, findings: out }
}
#[must_use] pub fn scan_rust_source(file: &str, src: &str) -> LintReport { scan_rust_source_with_opts(file, src, LintOptions::default()) }
pub(crate) fn collect_rs_files_opts(dir: &Path, skip: &[String], exclude_tests_dir: bool, out: &mut Vec<PathBuf>) -> Result<(), VerifyError> {
    let skipped = |p: &Path| skip.iter().any(|s| p.file_name().and_then(|n| n.to_str()) == Some(s.as_str()) || p.ends_with(s));
    if dir.is_file() { if !skipped(dir) { out.push(dir.to_path_buf()); } return Ok(()); }
    for entry in fs::read_dir(dir).map_err(|e| VerifyError::Io(format!("{}: {e}", dir.display())))? {
        let path = entry.map_err(|e| VerifyError::Io(e.to_string()))?.path();
        let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if path.is_dir() {
            if !(matches!(name, "target" | ".git") || (exclude_tests_dir && name == "tests")) {
                collect_rs_files_opts(&path, skip, exclude_tests_dir, out)?;
            }
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") && !skipped(&path) {
            out.push(path);
        }
    }
    Ok(())
}
/// Promote kernel-mode panic hazards (`LintKind::PanicCall`) from Warning to hard Error.
pub fn promote_kernel_strict(report: &mut LintReport) { for f in &mut report.findings { if f.kind == LintKind::PanicCall { f.severity = Severity::Error; } } }
/// Recursively scan all `.rs` files under `dir` (or a single `.rs` file) with explicit mode options.
pub fn scan_crate_dir_with_opts(dir: &Path, skip: &[String], opts: LintOptions) -> Result<LintReport, VerifyError> {
    #[cfg(not(miri))] let t0 = std::time::Instant::now();
    let (mut files, mut report) = (Vec::new(), LintReport::default()); collect_rs_files_opts(dir, skip, opts.exclude_cfg_test || opts.audit_external, &mut files)?;
    files.sort();
    let subs = crate::common::parallel_map_indexed(&files, |_, path| {
        let text = fs::read_to_string(path).map_err(|e| VerifyError::Io(format!("{}: {e}", path.display())))?;
        Ok::<_, VerifyError>(scan_rust_source_with_opts(&path.display().to_string(), &text, opts))
    });
    for item in subs {
        let sub = item?;
        report.files_scanned += sub.files_scanned; report.lines_scanned += sub.lines_scanned; report.bytes_scanned += sub.bytes_scanned; report.findings.extend(sub.findings);
    }
    #[cfg(not(miri))] { report.elapsed_us = t0.elapsed().as_micros() as u64; }
    Ok(report) }
pub fn scan_crate_dir(dir: &Path) -> Result<LintReport, VerifyError> { scan_crate_dir_skip(dir, &[]) }
pub fn scan_crate_dir_skip(dir: &Path, skip: &[String]) -> Result<LintReport, VerifyError> { scan_crate_dir_with_opts(dir, skip, LintOptions::default()) }
