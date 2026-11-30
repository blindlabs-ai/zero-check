use std::collections::{BTreeMap, BTreeSet};
pub type NodeId = usize;
pub type IrOp = Op<NodeId>;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArchProfile {
    X86_64Avx2,
    Aarch64Neon,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegBudget {
    pub max_gprs: usize,
    pub max_vecs: usize,
    pub simd_bits: usize,
    pub lanes_i64: usize,
}
impl ArchProfile {
    const SPECS: [(&'static str, RegBudget); 2] = [
        (
            "x86_64-avx2",
            RegBudget {
                max_gprs: 14,
                max_vecs: 16,
                simd_bits: 256,
                lanes_i64: 4,
            },
        ),
        (
            "aarch64-neon",
            RegBudget {
                max_gprs: 28,
                max_vecs: 32,
                simd_bits: 128,
                lanes_i64: 2,
            },
        ),
    ];

    #[must_use]
    pub const fn budget(self) -> RegBudget {
        Self::SPECS[self as usize].1
    }

    #[must_use]
    pub const fn name(self) -> &'static str {
        Self::SPECS[self as usize].0
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CmpKind {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
impl CmpKind {
    #[must_use]
    pub const fn negate(self) -> Self {
        [Self::Ne, Self::Eq, Self::Ge, Self::Gt, Self::Le, Self::Lt][(self as usize) % 6]
    }
    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
            Self::Ge => Self::Le,
            x => x,
        }
    }
    #[must_use]
    pub const fn eval(self, a: i64, b: i64) -> bool {
        match self {
            Self::Eq => a == b,
            Self::Ne => a != b,
            Self::Lt => a < b,
            Self::Le => a <= b,
            Self::Gt => a > b,
            Self::Ge => a >= b,
        }
    }
}
/// Generation-tagged ASan-class shadow-epoch allocation state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllocState {
    pub len: usize,
    pub alive: bool,
    pub init_mask: u64,
    pub generation: u32,
    pub all_init: bool,
}
impl AllocState {
    #[must_use]
    pub const fn full_mask(len: usize) -> u64 {
        if len >= 64 {
            u64::MAX
        } else if len == 0 {
            0
        } else {
            (1u64 << len) - 1
        }
    }
    #[must_use]
    pub const fn from_buf(buf: &BufSpec) -> Self {
        Self {
            len: buf.len,
            alive: true,
            init_mask: if buf.pre_init { Self::full_mask(buf.len) } else { 0 },
            generation: 1,
            all_init: buf.pre_init,
        }
    }
    #[must_use]
    pub const fn is_slot_init(self, idx: usize) -> bool {
        if self.all_init {
            true
        } else if idx < 64 {
            ((self.init_mask >> idx) & 1) != 0
        } else {
            false
        }
    }
    pub fn mark_init(&mut self, idx: usize) {
        if idx < 64 {
            self.init_mask |= 1u64 << idx;
        }
    }
    pub fn alloc(&mut self, len: usize) -> u32 {
        self.len = len;
        self.alive = true;
        self.init_mask = 0;
        self.all_init = false;
        self.generation = self.generation.wrapping_add(1);
        self.generation
    }
    pub fn free(&mut self) -> Result<u32, u32> {
        if !self.alive {
            return Err(self.generation);
        }
        self.alive = false;
        self.init_mask = 0;
        self.all_init = false;
        self.generation = self.generation.wrapping_add(1);
        Ok(self.generation)
    }
}
crate::define_errors!(pub VerifyError {
    InvalidBuffer(b: u8) => ("invalid buffer {b}"),
    InvalidParam(p: u8) => ("invalid param {p}"),
    InvalidNode(n: NodeId) => ("invalid node {n}"),
    WriteToReadOnly { buf: u8 } => ("write to read-only buffer {buf}"),
    NoAliasViolation { buf_a: u8, buf_b: u8, region: u16 } => (
        "noalias overlap: bufs {buf_a},{buf_b} in region {region}"
    ),
    UseAfterFree { node: NodeId, buf: u8, generation: u32 } => (
        "node {node}: use-after-free on buf {buf} (gen {generation})"
    ),
    DoubleFree { node: NodeId, buf: u8, generation: u32 } => (
        "node {node}: double-free on buf {buf} (gen {generation})"
    ),
    UninitializedRead { node: NodeId, buf: u8, idx_lo: i64, idx_hi: i64 } => (
        "node {node}: uninitialized read on buf {buf} idx [{idx_lo},{idx_hi}]"
    ),
    OutOfBounds { node: NodeId, idx_lo: i64, idx_hi: i64, limit: usize } => (
        "node {node}: idx [{idx_lo},{idx_hi}] outside 0..{limit}"
    ),
    IntOverflow { node: NodeId } => ("node {node}: signed i64 overflow"),
    ShiftOverflow { node: NodeId, lo: i64, hi: i64 } => ("node {node}: shift [{lo},{hi}] outside 0..64"),
    DivByZero { node: NodeId } => ("node {node}: div/rem by zero or i64::MIN / -1"),
    ExplicitPanic { node: NodeId } => ("node {node}: reachable panic/assert/unwrap"),
    Utf8CharBoundary { detail: String } => ("utf8 char boundary: {detail}"),
    RegisterSpill {
        profile: ArchProfile,
        peak_gprs: usize,
        max_gprs: usize,
        peak_vecs: usize,
        max_vecs: usize
    } => (
        "register spill on {}: gprs {peak_gprs}/{max_gprs}, vecs {peak_vecs}/{max_vecs}",
        profile.name()
    ),
    CounterexampleFound { node: NodeId, fault: u8, inputs: Vec<i64> } => (
        "counterexample node {node} fault 0x{fault:02x}: {inputs:?}"
    ),
    LintViolations { count: usize } => ("static Rust linter found {count} error(s)"),
    Ntf1Violation(msg: String) => ("ntf1 violation: {msg}"),
    Io(msg: String) => ("io error: {msg}"),
});
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Domain {
    pub lo: i64,
    pub hi: i64,
    pub modulus: i64,
    pub rem: i64,
}
fn gcd_i128(a: i128, b: i128) -> i128 {
    let (mut ua, mut ub) = (a.unsigned_abs(), b.unsigned_abs());
    while ub != 0 {
        let t = ua % ub;
        ua = ub;
        ub = t;
    }
    if ua == 0 {
        1
    } else {
        (ua.min(i128::MAX as u128)) as i128
    }
}
fn ext_gcd_i128(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r, mut old_s, mut s, mut old_t, mut t) = (a, b, 1i128, 0i128, 0i128, 1i128);
    while r != 0 {
        let q = old_r.wrapping_div(r);
        (old_r, r) = (r, old_r.wrapping_sub(q.wrapping_mul(r)));
        (old_s, s) = (s, old_s.wrapping_sub(q.wrapping_mul(s)));
        (old_t, t) = (t, old_t.wrapping_sub(q.wrapping_mul(t)));
    }
    if old_r < 0 {
        (old_r.wrapping_neg(), old_s.wrapping_neg(), old_t.wrapping_neg())
    } else {
        (old_r, old_s, old_t)
    }
}
fn gcd_i64(a: i64, b: i64) -> i64 {
    let g = gcd_i128(i128::from(a), i128::from(b));
    if g > i128::from(i64::MAX) {
        1
    } else {
        g as i64
    }
}
impl Domain {
    #[must_use]
    pub const fn top() -> Self {
        Self {
            lo: i64::MIN,
            hi: i64::MAX,
            modulus: 1,
            rem: 0,
        }
    }
    #[must_use]
    pub const fn range(lo: i64, hi: i64) -> Self {
        if lo <= hi {
            Self {
                lo,
                hi,
                modulus: 1,
                rem: 0,
            }
        } else {
            Self::top()
        }
    }
    #[must_use]
    pub const fn exact(v: i64) -> Self {
        Self {
            lo: v,
            hi: v,
            modulus: 1,
            rem: 0,
        }
    }
    #[must_use]
    pub fn congruent(lo: i64, hi: i64, modulus: i64, rem: i64) -> Self {
        if lo > hi {
            return Self::top();
        } else if lo == hi {
            return Self::exact(lo);
        }
        let m = if modulus > 1 { modulus } else { 1 };
        let d = Self {
            lo,
            hi,
            modulus: m,
            rem: rem.rem_euclid(m),
        };
        d.tighten().unwrap_or(d)
    }
    #[must_use]
    pub fn canonicalize(self) -> Self {
        self.tighten().unwrap_or_else(Self::top)
    }
    #[must_use]
    pub const fn is_const(self) -> Option<i64> {
        if self.lo != self.hi || self.modulus < 1 || self.rem < 0 || self.rem >= self.modulus {
            return None;
        }
        if self.modulus == 1 {
            return Some(self.lo);
        }
        let r = self.lo % self.modulus;
        if (if r < 0 { r + self.modulus } else { r }) == self.rem {
            Some(self.lo)
        } else {
            None
        }
    }
    #[must_use]
    pub const fn is_nonneg(self) -> bool {
        self.lo <= self.hi && self.lo >= 0
    }
    #[must_use]
    pub fn contains(self, v: i64) -> bool {
        self.modulus >= 1
            && self.rem >= 0
            && self.rem < self.modulus
            && v >= self.lo
            && v <= self.hi
            && (self.modulus == 1 || v.rem_euclid(self.modulus) == self.rem)
    }
    #[must_use]
    pub fn width_u128(self) -> u128 {
        if self.lo <= self.hi {
            (i128::from(self.hi) - i128::from(self.lo)) as u128
        } else {
            0
        }
    }
    #[must_use]
    pub fn tighten(self) -> Option<Self> {
        if self.lo > self.hi || self.modulus < 1 || self.rem < 0 || self.rem >= self.modulus {
            return None;
        }
        if self.modulus == 1 {
            return Some(self);
        }
        let (m, r, lo128, hi128) = (
            i128::from(self.modulus),
            i128::from(self.rem),
            i128::from(self.lo),
            i128::from(self.hi),
        );
        let (nlo, nhi) = (
            lo128 + (r - lo128.rem_euclid(m)).rem_euclid(m),
            hi128 - (hi128.rem_euclid(m) - r).rem_euclid(m),
        );
        if nlo > nhi || nlo < i128::from(i64::MIN) || nhi > i128::from(i64::MAX) {
            None
        } else if nlo == nhi {
            Some(Self::exact(nlo as i64))
        } else {
            Some(Self {
                lo: nlo as i64,
                hi: nhi as i64,
                modulus: self.modulus,
                rem: self.rem,
            })
        }
    }
    #[must_use]
    pub fn split_mid(self) -> Option<(Self, Self)> {
        let d = self.tighten()?;
        if d.lo >= d.hi {
            return None;
        }
        let mid = d.lo.wrapping_add(((i128::from(d.hi) - i128::from(d.lo)) / 2) as i64);
        Some((
            Self { hi: mid, ..d }.tighten()?,
            Self {
                lo: mid.wrapping_add(1),
                ..d
            }
            .tighten()?,
        ))
    }
    #[must_use]
    pub fn split_mod2(self) -> Option<(Self, Self)> {
        let d = self.tighten()?;
        if d.lo >= d.hi || d.modulus > i64::MAX / 4 {
            return None;
        }
        let m2 = d.modulus * 2;
        Some((
            Self {
                modulus: m2,
                rem: d.rem,
                ..d
            }
            .tighten()?,
            Self {
                modulus: m2,
                rem: d.rem + d.modulus,
                ..d
            }
            .tighten()?,
        ))
    }
    #[must_use]
    pub fn rem_mod(self, d: i64) -> Option<i64> {
        if d <= 0 || self.lo > self.hi || self.modulus < 1 || self.rem < 0 || self.rem >= self.modulus {
            None
        } else if let Some(c) = self.is_const() {
            Some(c.rem_euclid(d))
        } else if self.modulus > 1 && self.modulus % d == 0 {
            Some(self.rem.rem_euclid(d))
        } else {
            None
        }
    }
    #[must_use]
    pub fn try_meet(self, other: Self) -> Option<Self> {
        let (lo, hi) = (self.lo.max(other.lo), self.hi.min(other.hi));
        if lo > hi
            || self.modulus < 1
            || other.modulus < 1
            || self.rem < 0
            || self.rem >= self.modulus
            || other.rem < 0
            || other.rem >= other.modulus
        {
            return None;
        }
        if self.modulus == 1 {
            return Self {
                lo,
                hi,
                modulus: other.modulus,
                rem: other.rem,
            }
            .tighten();
        }
        if other.modulus == 1 {
            return Self {
                lo,
                hi,
                modulus: self.modulus,
                rem: self.rem,
            }
            .tighten();
        }
        let (m1, r1, m2, r2) = (
            i128::from(self.modulus),
            i128::from(self.rem),
            i128::from(other.modulus),
            i128::from(other.rem),
        );
        let (g, s, _) = ext_gcd_i128(m1, m2);
        let diff = r2 - r1;
        if diff % g != 0 {
            return None;
        }
        let (m1_g, m2_g) = (m1 / g, m2 / g);
        let lcm = m1_g.checked_mul(m2)?;
        let k = ((diff / g).rem_euclid(m2_g) * s.rem_euclid(m2_g)).rem_euclid(m2_g);
        let r = (r1 + m1 * k).rem_euclid(lcm);
        let (lo128, hi128) = (i128::from(lo), i128::from(hi));
        let (nlo, nhi) = (
            lo128 + (r - lo128.rem_euclid(lcm)).rem_euclid(lcm),
            hi128 - (hi128.rem_euclid(lcm) - r).rem_euclid(lcm),
        );
        if nlo > nhi || nlo < i128::from(i64::MIN) || nhi > i128::from(i64::MAX) {
            return None;
        }
        if nlo == nhi {
            return Some(Self::exact(nlo as i64));
        }
        if lcm <= i128::from(i64::MAX / 2) {
            Some(Self {
                lo: nlo as i64,
                hi: nhi as i64,
                modulus: lcm as i64,
                rem: r as i64,
            })
        } else {
            let (modulus, rem) = if other.modulus > self.modulus {
                (other.modulus, other.rem)
            } else {
                (self.modulus, self.rem)
            };
            Self {
                lo: nlo as i64,
                hi: nhi as i64,
                modulus,
                rem,
            }
            .tighten()
        }
    }
    #[must_use]
    pub fn meet(self, other: Self) -> Self {
        self.try_meet(other).unwrap_or_else(|| self.canonicalize())
    }
    #[must_use]
    pub fn join(self, other: Self) -> Self {
        let (a, b) = (self.canonicalize(), other.canonicalize());
        if a == b {
            return a;
        }
        let (lo, hi) = (a.lo.min(b.lo), a.hi.max(b.hi));
        if lo == hi {
            return Self::exact(lo);
        }
        let (m1, r1) = a
            .is_const()
            .map_or((i128::from(a.modulus), i128::from(a.rem)), |c| (0, i128::from(c)));
        let (m2, r2) = b
            .is_const()
            .map_or((i128::from(b.modulus), i128::from(b.rem)), |c| (0, i128::from(c)));
        let g1 = if m1 == 0 {
            m2
        } else if m2 == 0 {
            m1
        } else {
            gcd_i128(m1, m2)
        };
        let diff = (r1 - r2).abs();
        let g = if g1 == 0 {
            diff
        } else if diff == 0 {
            g1
        } else {
            gcd_i128(g1, diff)
        };
        let m = if g > 1 && g <= i128::from(i64::MAX / 2) {
            g as i64
        } else {
            1
        };
        Self::congruent(lo, hi, m, r1.rem_euclid(i128::from(m)) as i64)
    }
    fn from_i128(lo: i128, hi: i128, modulus: i64, rem: i64) -> (Self, bool) {
        if lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX) && lo <= hi {
            (Self::congruent(lo as i64, hi as i64, modulus, rem), false)
        } else {
            (Self::top(), true)
        }
    }
    #[must_use]
    pub fn eval_add_sub(self, rhs: Self, is_sub: bool) -> (Self, bool) {
        let (a, b) = (self.canonicalize(), rhs.canonicalize());
        let (g, ra, rb) = match (a.is_const(), b.is_const()) {
            (Some(x), Some(y)) => (1i64, i128::from(x), i128::from(y)),
            (None, Some(y)) => (a.modulus, i128::from(a.rem), i128::from(y)),
            (Some(x), None) => (b.modulus, i128::from(x), i128::from(b.rem)),
            (None, None) => (gcd_i64(a.modulus, b.modulus), i128::from(a.rem), i128::from(b.rem)),
        };
        let (g128, (a0, a1, b0, b1)) = (
            i128::from(g),
            (i128::from(a.lo), i128::from(a.hi), i128::from(b.lo), i128::from(b.hi)),
        );
        if is_sub {
            Self::from_i128(a0 - b1, a1 - b0, g, (ra - rb).rem_euclid(g128) as i64)
        } else {
            Self::from_i128(a0 + b0, a1 + b1, g, (ra + rb).rem_euclid(g128) as i64)
        }
    }
    #[must_use]
    pub fn eval_square(self) -> (Self, bool) {
        let a = self.canonicalize();
        let (a0, a1) = (i128::from(a.lo), i128::from(a.hi));
        let (p0, p1) = (a0 * a0, a1 * a1);
        let lo = if a.lo <= 0 && a.hi >= 0 {
            if a.contains(0) {
                0
            } else {
                let pos = i128::from(a.rem);
                let neg = pos - i128::from(a.modulus);
                (pos * pos).min(neg * neg)
            }
        } else {
            p0.min(p1)
        };
        let (m, r) = if a.modulus > 1 {
            let (m128, r128) = (i128::from(a.modulus), i128::from(a.rem));
            let lifted = m128.saturating_mul(gcd_i128(m128 + 2 * r128, 2 * m128));
            let mm = if lifted <= i128::from(i64::MAX / 2) {
                lifted
            } else {
                m128
            };
            (mm as i64, (r128 * r128).rem_euclid(mm) as i64)
        } else {
            (1, 0)
        };
        Self::from_i128(lo, p0.max(p1), m, r)
    }
    #[must_use]
    pub fn eval_mul(self, rhs: Self) -> (Self, bool) {
        let (a, b) = (self.canonicalize(), rhs.canonicalize());
        if a.is_const() == Some(0) || b.is_const() == Some(0) {
            return (Self::exact(0), false);
        }
        let (a0, a1, b0, b1) = (i128::from(a.lo), i128::from(a.hi), i128::from(b.lo), i128::from(b.hi));
        let p = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
        let (lo, hi, cap) = (
            p.into_iter().min().unwrap_or(i128::from(i64::MIN)),
            p.into_iter().max().unwrap_or(i128::from(i64::MAX)),
            i128::from(i64::MAX / 2),
        );
        let scale = |dm: i64, dr: i64, c: i64| {
            let mm = i128::from(dm).saturating_mul(i128::from(c).abs());
            if mm > 1 && mm <= cap {
                (mm as i64, (i128::from(dr) * i128::from(c)).rem_euclid(mm) as i64)
            } else {
                (1, 0)
            }
        };
        let (m, rem) = if let Some(c) = b.is_const() {
            scale(a.modulus, a.rem, c)
        } else if let Some(c) = a.is_const() {
            scale(b.modulus, b.rem, c)
        } else {
            let (ma, ra, mb, rb) = (
                i128::from(a.modulus),
                i128::from(a.rem),
                i128::from(b.modulus),
                i128::from(b.rem),
            );
            let mm = gcd_i128(
                gcd_i128(ma.saturating_mul(mb), ma.saturating_mul(rb)),
                mb.saturating_mul(ra),
            );
            if mm > 1 && mm <= cap {
                (mm as i64, (ra * rb).rem_euclid(mm) as i64)
            } else {
                (1, 0)
            }
        };
        Self::from_i128(lo, hi, m, rem)
    }
    #[must_use]
    pub fn eval_div_rem(self, rhs_raw: Self, is_rem: bool) -> (Self, bool) {
        let (Some(lhs), Some(rhs)) = (self.tighten(), rhs_raw.tighten()) else {
            return (Self::top(), true);
        };
        if rhs.contains(0) || (lhs.lo == i64::MIN && rhs.contains(-1)) {
            return (Self::top(), true);
        }
        if let (Some(a), Some(b)) = (lhs.is_const(), rhs.is_const()) {
            return (Self::exact(if is_rem { a.wrapping_rem(b) } else { a.wrapping_div(b) }), false);
        }
        if !is_rem {
            let (mut lo, mut hi) = (i64::MAX, i64::MIN);
            for d in [rhs.lo, rhs.hi, rhs.rem, rhs.rem - rhs.modulus] {
                if d != 0 && d >= rhs.lo && d <= rhs.hi {
                    for a in [lhs.lo, lhs.hi] {
                        let q = a.wrapping_div(d);
                        lo = lo.min(q);
                        hi = hi.max(q);
                    }
                }
            }
            return (Self::range(lo, hi), false);
        }
        if let Some(d) = rhs.is_const().filter(|&d| d > 0) {
            if !lhs.is_nonneg() {
                return (Self::range(-(d - 1), d - 1), false);
            }
            if lhs.hi < d {
                return (lhs, false);
            }
            let g = gcd_i64(lhs.modulus, d);
            return if g > 1 {
                let g_pos = g.max(2);
                let r0 = lhs.rem.rem_euclid(g_pos);
                (Self::congruent(r0, r0 + ((d - 1 - r0) / g_pos) * g_pos, g_pos, r0), false)
            } else {
                (Self::range(0, d - 1), false)
            };
        }
        let lim = (i128::from(rhs.lo).abs().max(i128::from(rhs.hi).abs()) - 1).min(i128::from(i64::MAX)) as i64;
        (Self::range(if lhs.is_nonneg() { 0 } else { -lim }, lim), false)
    }
    #[must_use]
    pub fn eval_shl(self, s: u8) -> (Self, bool) {
        let a = self.canonicalize();
        if s >= 64 {
            (Self::top(), true)
        } else if s == 63 {
            (Self::top(), false)
        } else {
            (
                Self::from_i128(
                    i128::from(a.lo) << s,
                    i128::from(a.hi) << s,
                    if s > 0 && s < 62 { 1i64 << s } else { 1 },
                    0,
                )
                .0,
                false,
            )
        }
    }
    #[must_use]
    pub fn eval_shr(self, s: u8) -> (Self, bool) {
        let a = self.canonicalize();
        if s >= 64 {
            (Self::top(), true)
        } else {
            (Self::range(a.lo >> s, a.hi >> s), false)
        }
    }
    #[must_use]
    pub fn eval_bit(self, rhs: Self, kind: u8) -> Self {
        let (a, b) = (self.canonicalize(), rhs.canonicalize());
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            return Self::exact(match kind {
                0 => x & y,
                1 => x | y,
                _ => x ^ y,
            });
        }
        if kind == 0 {
            return match (a.is_nonneg(), b.is_nonneg()) {
                (true, true) => Self::range(0, a.hi.min(b.hi)),
                (false, true) => Self::range(0, b.hi),
                (true, false) => Self::range(0, a.hi),
                _ => Self::top(),
            };
        }
        if a.is_nonneg() && b.is_nonneg() {
            let (lo, mv) = (if kind == 1 { a.lo.max(b.lo) } else { 0 }, a.hi.max(b.hi) as u64);
            let hi = if mv == 0 {
                0
            } else {
                ((1u64 << (64 - mv.leading_zeros()).min(63)) - 1) as i64
            };
            return Self::range(lo, hi);
        }
        Self::top()
    }
    #[must_use]
    pub fn eval_cmp(self, kind: CmpKind, rhs: Self) -> Self {
        let (a, b) = (self.canonicalize(), rhs.canonicalize());
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            return Self::exact(i64::from(kind.eval(x, y)));
        }
        match kind {
            CmpKind::Eq => a.try_meet(b).is_none().then_some(0),
            CmpKind::Ne => a.try_meet(b).is_none().then_some(1),
            CmpKind::Lt => {
                if a.hi < b.lo {
                    Some(1)
                } else if a.lo >= b.hi {
                    Some(0)
                } else {
                    None
                }
            }
            CmpKind::Le => {
                if a.hi <= b.lo {
                    Some(1)
                } else if a.lo > b.hi {
                    Some(0)
                } else {
                    None
                }
            }
            CmpKind::Gt => {
                if a.lo > b.hi {
                    Some(1)
                } else if a.hi <= b.lo {
                    Some(0)
                } else {
                    None
                }
            }
            CmpKind::Ge => {
                if a.lo >= b.hi {
                    Some(1)
                } else if a.hi < b.lo {
                    Some(0)
                } else {
                    None
                }
            }
        }
        .map_or(Self::range(0, 1), Self::exact)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BufSpec {
    pub id: u8,
    pub name: String,
    pub len: usize,
    pub mutable: bool,
    pub region: u16,
    pub offset: usize,
    pub elem_domain: Domain,
    pub pre_init: bool,
}
crate::define_ops!(@0 pure Param(u8), @0 pure Const(i64), @0s eff Alloc { buf: u8, len: usize }, @0 eff Free(u8),
    @1s eff CheckGen { buf: u8, expected: Id }, @1s eff Load { buf: u8, idx: Id },
    @2s eff Store { buf: u8, idx: Id, val: Id }, @1s pure BoundsCheck { idx: Id, limit: usize },
    @2 pure DynBoundsCheck(Id, Id), @1t pure PanicIfZero(Id, u8),
    @2 pure Add(Id, Id), @2 pure Sub(Id, Id), @2 pure Mul(Id, Id),
    @2 pure WrapAdd(Id, Id), @2 pure WrapSub(Id, Id), @2 pure WrapMul(Id, Id),
    @2 pure Div(Id, Id), @2 pure Rem(Id, Id), @1t pure Shl(Id, u8), @1t pure Shr(Id, u8), @1t pure Tzcnt(Id, u8),
    @2 pure ShlVar(Id, Id), @2 pure ShrVar(Id, Id),
    @2 pure BitAnd(Id, Id), @2 pure BitOr(Id, Id), @2 pure BitXor(Id, Id),
    @2k pure Cmp(CmpKind, Id, Id), @3s pure Select { cond: Id, t_val: Id, f_val: Id },);
impl<Id: Copy> Op<Id> {
    pub fn eval_dom(
        self,
        dom: impl Fn(Id) -> Domain,
        pdom: impl Fn(u8) -> Domain,
        bdom: impl Fn(u8) -> Domain,
    ) -> Domain {
        match self {
            Self::Param(p) => pdom(p),
            Self::Const(c) => Domain::exact(c),
            Self::Alloc { .. } => Domain::range(1, i64::MAX),
            Self::Free(_) => Domain::exact(0),
            Self::CheckGen { expected, .. } => dom(expected),
            Self::Load { buf, .. } => bdom(buf),
            Self::Store { val, .. } => dom(val),
            Self::BoundsCheck { idx, limit } => {
                if limit > 0 {
                    dom(idx).meet(Domain::range(0, i64::try_from(limit - 1).unwrap_or(i64::MAX)))
                } else {
                    Domain::top()
                }
            }
            Self::DynBoundsCheck(idx, len) => {
                let dl = dom(len).canonicalize();
                if dl.hi > 0 {
                    dom(idx).meet(Domain::range(0, dl.hi - 1))
                } else {
                    Domain::top()
                }
            }
            Self::PanicIfZero(cond, _) => dom(cond),
            Self::Add(a, b) | Self::WrapAdd(a, b) => dom(a).eval_add_sub(dom(b), false).0,
            Self::Sub(a, b) | Self::WrapSub(a, b) => dom(a).eval_add_sub(dom(b), true).0,
            Self::Mul(a, b) | Self::WrapMul(a, b) => dom(a).eval_mul(dom(b)).0,
            Self::Div(a, b) => dom(a).eval_div_rem(dom(b), false).0,
            Self::Rem(a, b) => dom(a).eval_div_rem(dom(b), true).0,
            Self::Shl(a, s) => dom(a).eval_shl(s).0,
            Self::Shr(a, s) => dom(a).eval_shr(s).0,
            Self::Tzcnt(a, bits) => {
                let d = dom(a).canonicalize();
                if let Some(c) = d.is_const() {
                    let v = c as u64;
                    let tz = if bits >= 64 {
                        v.trailing_zeros()
                    } else {
                        (v | (1u64 << bits)).trailing_zeros()
                    };
                    Domain::exact(i64::from(tz))
                } else if d.lo >= 1 && d.lo <= d.hi && (bits >= 64 || (bits < 63 && d.hi < (1i64 << bits))) {
                    let hi_bit = 63u32.saturating_sub((d.hi as u64).leading_zeros());
                    let max_tz = hi_bit.min(u32::from(bits.saturating_sub(1)));
                    Domain::range(0, i64::from(max_tz))
                } else if !d.contains(0)
                    && (bits >= 64
                        || (bits < 63 && {
                            let m = 1i64 << bits;
                            d.lo > -m && d.hi < m
                        }))
                {
                    Domain::range(0, i64::from(bits.saturating_sub(1)))
                } else {
                    Domain::range(0, i64::from(bits))
                }
            }
            Self::ShlVar(a, b) => dom(b)
                .is_const()
                .filter(|&s| (0..64).contains(&s))
                .map_or(Domain::top(), |s| dom(a).eval_shl(s as u8).0),
            Self::ShrVar(a, b) => {
                let (da, db) = (dom(a).canonicalize(), dom(b).canonicalize());
                if db.lo >= 0 && db.hi < 64 {
                    if da.is_nonneg() {
                        Domain::range(da.lo >> db.hi, da.hi >> db.lo)
                    } else {
                        Domain::range(da.lo >> db.lo, da.hi >> db.lo)
                    }
                } else {
                    Domain::top()
                }
            }
            Self::BitAnd(a, b) => dom(a).eval_bit(dom(b), 0),
            Self::BitOr(a, b) => dom(a).eval_bit(dom(b), 1),
            Self::BitXor(a, b) => dom(a).eval_bit(dom(b), 2),
            Self::Cmp(k, a, b) => dom(a).eval_cmp(k, dom(b)),
            Self::Select { cond, t_val, f_val } => {
                let cd = dom(cond).canonicalize();
                if cd.is_const() == Some(0) {
                    dom(f_val)
                } else if !cd.contains(0) {
                    dom(t_val)
                } else {
                    dom(t_val).join(dom(f_val))
                }
            }
        }
    }
}
#[derive(Clone, Debug)]
pub struct Program {
    pub name: String,
    pub bufs: Vec<BufSpec>,
    pub param_domains: Vec<Domain>,
    pub param_names: Vec<String>,
    pub nodes: Vec<IrOp>,
    pub node_guards: Vec<Option<(NodeId, bool)>>,
    pub outputs: Vec<NodeId>,
    pub simd_lanes: usize,
    pub check_reg_budget: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofStatus {
    ProvenSafe,
    DefiniteBug(VerifyError),
    Uncertain(VerifyError),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScheduleReport {
    pub profile: ArchProfile,
    pub peak_gprs: usize,
    pub peak_vecs: usize,
    pub live_nodes: usize,
}
#[derive(Clone, Debug)]
pub struct AbstractReport {
    pub domains: Vec<Domain>,
    pub status: ProofStatus,
    pub schedule: ScheduleReport,
    pub checks_proven: usize,
}
fn uf_find(uf: &[usize], x: usize) -> usize {
    uf.get(x).copied().unwrap_or(x)
}
fn uf_union(uf: &mut [usize], doms: &mut [Domain], a: usize, b: usize) {
    let (mut ra, mut rb) = (uf_find(uf, a), uf_find(uf, b));
    if ra == rb {
        return;
    }
    if ra > rb {
        std::mem::swap(&mut ra, &mut rb);
    }
    for slot in uf.iter_mut() {
        if *slot == rb {
            *slot = ra;
        }
    }
    if let (Some(&da), Some(&db)) = (doms.get(ra), doms.get(rb)) {
        if let Some(slot) = doms.get_mut(ra) {
            *slot = da.meet(db);
        }
    }
}
fn env_dom(env: &BTreeMap<usize, Domain>, base: &[Domain], uf: &[usize], id: NodeId) -> Domain {
    let r = uf_find(uf, id);
    env.get(&r)
        .copied()
        .unwrap_or_else(|| base.get(r).copied().unwrap_or_else(Domain::top))
}
#[derive(Clone, Default)]
struct RelOverlay {
    doms: BTreeMap<usize, Domain>,
    diffs: BTreeMap<(usize, usize), i128>,
}
fn classify_min_max(
    nodes: &[IrOp],
    uf: &[usize],
    cond: NodeId,
    t_val: NodeId,
    f_val: NodeId,
) -> Option<(bool, NodeId, NodeId)> {
    let Op::Cmp(k, a, b) = nodes[cond] else {
        return None;
    };
    let (ra, rb, rt, rf) = (uf_find(uf, a), uf_find(uf, b), uf_find(uf, t_val), uf_find(uf, f_val));
    match (k, (rt, rf) == (ra, rb), (rt, rf) == (rb, ra)) {
        (CmpKind::Lt | CmpKind::Le, true, _) | (CmpKind::Gt | CmpKind::Ge, _, true) => Some((true, a, b)),
        (CmpKind::Gt | CmpKind::Ge, true, _) | (CmpKind::Lt | CmpKind::Le, _, true) => Some((false, a, b)),
        _ => None,
    }
}
#[derive(Clone, Copy)]
struct GuardCtx<'a> {
    prog: &'a Program,
    base: &'a [Domain],
    uf: &'a [usize],
}
impl GuardCtx<'_> {
    fn get(self, ov: &RelOverlay, id: NodeId) -> Domain {
        env_dom(&ov.doms, self.base, self.uf, id)
    }
    fn decompose(self, ov: &RelOverlay, mut id: NodeId) -> (usize, i128) {
        let mut off = 0i128;
        for _ in 0..8 {
            match self.prog.nodes[id] {
                Op::BoundsCheck { idx, .. } | Op::DynBoundsCheck(idx, _) => id = idx,
                Op::Add(a, b) | Op::WrapAdd(a, b) => {
                    let (da, db) = (self.get(ov, a), self.get(ov, b));
                    if let Some(k) = db.is_const().filter(|&k| !da.eval_add_sub(Domain::exact(k), false).1) {
                        off += i128::from(k);
                        id = a;
                        continue;
                    }
                    if let Some(k) = da.is_const().filter(|&k| !db.eval_add_sub(Domain::exact(k), false).1) {
                        off += i128::from(k);
                        id = b;
                        continue;
                    }
                    break;
                }
                Op::Sub(a, b) | Op::WrapSub(a, b) => {
                    let (da, db) = (self.get(ov, a), self.get(ov, b));
                    if let Some(k) = db.is_const().filter(|&k| !da.eval_add_sub(Domain::exact(k), true).1) {
                        off -= i128::from(k);
                        id = a;
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }
        (uf_find(self.uf, id), off)
    }
    fn diff_ub_rec(self, ov: &RelOverlay, a: NodeId, b: NodeId, d: u8) -> i128 {
        let (da, db) = (self.get(ov, a), self.get(ov, b));
        let mut ub = i128::from(da.hi) - i128::from(db.lo);
        let ((ra, oa), (rb, ob)) = (self.decompose(ov, a), self.decompose(ov, b));
        if ra == rb {
            ub = ub.min(oa - ob);
        } else if let Some(&w) = ov.diffs.get(&(ra, rb)) {
            ub = ub.min(w.saturating_add(oa - ob));
        }
        if d < 2 {
            if let Op::Select { cond, t_val, f_val } = self.prog.nodes[a] {
                if let Some((true, x, y)) = classify_min_max(&self.prog.nodes, self.uf, cond, t_val, f_val) {
                    ub = ub
                        .min(self.diff_ub_rec(ov, x, b, d + 1))
                        .min(self.diff_ub_rec(ov, y, b, d + 1));
                }
            }
            if let Op::Select { cond, t_val, f_val } = self.prog.nodes[b] {
                if let Some((false, x, y)) = classify_min_max(&self.prog.nodes, self.uf, cond, t_val, f_val) {
                    ub = ub
                        .min(self.diff_ub_rec(ov, a, x, d + 1))
                        .min(self.diff_ub_rec(ov, a, y, d + 1));
                }
            }
        }
        ub
    }
    fn diff_ub(self, ov: &RelOverlay, a: NodeId, b: NodeId) -> i128 {
        self.diff_ub_rec(ov, a, b, 0)
    }
    fn eval_rel_cmp(self, ov: &RelOverlay, k: CmpKind, a: NodeId, b: NodeId) -> Option<bool> {
        if let Some(c) = self.get(ov, a).eval_cmp(k, self.get(ov, b)).is_const() {
            return Some(c != 0);
        }
        let (ab, ba) = (self.diff_ub(ov, a, b), self.diff_ub(ov, b, a));
        match k {
            CmpKind::Lt => {
                if ab <= -1 {
                    Some(true)
                } else if ba <= 0 {
                    Some(false)
                } else {
                    None
                }
            }
            CmpKind::Le => {
                if ab <= 0 {
                    Some(true)
                } else if ba <= -1 {
                    Some(false)
                } else {
                    None
                }
            }
            CmpKind::Gt => {
                if ba <= -1 {
                    Some(true)
                } else if ab <= 0 {
                    Some(false)
                } else {
                    None
                }
            }
            CmpKind::Ge => {
                if ba <= 0 {
                    Some(true)
                } else if ab <= -1 {
                    Some(false)
                } else {
                    None
                }
            }
            CmpKind::Eq => {
                if ab <= 0 && ba <= 0 {
                    Some(true)
                } else if ab <= -1 || ba <= -1 {
                    Some(false)
                } else {
                    None
                }
            }
            CmpKind::Ne => {
                if ab <= -1 || ba <= -1 {
                    Some(true)
                } else if ab <= 0 && ba <= 0 {
                    Some(false)
                } else {
                    None
                }
            }
        }
    }
    fn eval_rel_bool(self, ov: &RelOverlay, id: NodeId, depth: u8) -> Option<bool> {
        let d = self.get(ov, id);
        if d.is_const() == Some(0) {
            return Some(false);
        }
        if !d.contains(0) {
            return Some(true);
        }
        if depth >= 8 {
            return None;
        }
        match self.prog.nodes[id] {
            Op::Cmp(k, a, b) => self.eval_rel_cmp(ov, k, a, b),
            Op::BitAnd(a, b) | Op::BitOr(a, b) => {
                let (da, db) = (self.get(ov, a), self.get(ov, b));
                if da.lo < 0 || da.hi > 1 || db.lo < 0 || db.hi > 1 {
                    return None;
                }
                let (va, vb) = (
                    self.eval_rel_bool(ov, a, depth + 1),
                    self.eval_rel_bool(ov, b, depth + 1),
                );
                if matches!(self.prog.nodes[id], Op::BitAnd(_, _)) {
                    match (va, vb) {
                        (Some(false), _) | (_, Some(false)) => Some(false),
                        (Some(true), Some(true)) => Some(true),
                        _ => None,
                    }
                } else {
                    match (va, vb) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    }
                }
            }
            _ => None,
        }
    }
    fn add_diff(self, ov: &mut RelOverlay, u: usize, v: usize, c: i128) -> Option<()> {
        if u == v {
            return (c >= 0).then_some(());
        }
        if ov.diffs.get(&(u, v)).is_some_and(|&old| old <= c) {
            return Some(());
        }
        if ov.diffs.get(&(v, u)).is_some_and(|&rev| c.saturating_add(rev) < 0) {
            return None;
        }
        let mut inc_u = vec![(u, 0i128)];
        let mut out_v = vec![(v, 0i128)];
        for (&(x, y), &w) in &ov.diffs {
            if y == u {
                inc_u.push((x, w));
            }
            if x == v {
                out_v.push((y, w));
            }
        }
        let mut updates = Vec::new();
        for &(x, w1) in &inc_u {
            for &(y, w2) in &out_v {
                let w = w1.saturating_add(c).saturating_add(w2);
                if x == y {
                    if w < 0 {
                        return None;
                    }
                    continue;
                }
                if ov.diffs.get(&(y, x)).is_some_and(|&rev| w.saturating_add(rev) < 0) {
                    return None;
                }
                if !ov.diffs.get(&(x, y)).is_some_and(|&old| old <= w) {
                    updates.push((x, y, w));
                }
            }
        }
        for (x, y, w) in updates {
            if ov.diffs.len() >= 128 && !ov.diffs.contains_key(&(x, y)) {
                continue;
            }
            if ov.diffs.get(&(x, y)).is_some_and(|&old| old <= w) {
                continue;
            }
            if ov.diffs.get(&(y, x)).is_some_and(|&rev| w.saturating_add(rev) < 0) {
                return None;
            }
            ov.diffs.insert((x, y), w);
            let (dx, dy) = (self.get(ov, x), self.get(ov, y));
            let x_hi = i128::from(dy.hi).saturating_add(w);
            if x_hi < i128::from(i64::MIN) {
                return None;
            }
            if x_hi < i128::from(dx.hi) {
                self.tighten(ov, x, Domain::range(i64::MIN, x_hi as i64))?;
            }
            let dx2 = self.get(ov, x);
            let y_lo = i128::from(dx2.lo).saturating_sub(w);
            if y_lo > i128::from(i64::MAX) {
                return None;
            }
            if y_lo > i128::from(dy.lo) {
                self.tighten(ov, y, Domain::range(y_lo as i64, i64::MAX))?;
            }
        }
        Some(())
    }
    fn add_rel_bound(self, ov: &mut RelOverlay, eff: CmpKind, ra: usize, rb: usize, rhs: i128) -> Option<()> {
        match eff {
            CmpKind::Lt => self.add_diff(ov, ra, rb, rhs.saturating_sub(1)),
            CmpKind::Le => self.add_diff(ov, ra, rb, rhs),
            CmpKind::Gt => self.add_diff(ov, rb, ra, (-rhs).saturating_sub(1)),
            CmpKind::Ge => self.add_diff(ov, rb, ra, -rhs),
            CmpKind::Eq => {
                self.add_diff(ov, ra, rb, rhs)?;
                self.add_diff(ov, rb, ra, -rhs)
            }
            CmpKind::Ne => {
                if ra == rb && rhs == 0 {
                    None
                } else {
                    Some(())
                }
            }
        }
    }
    fn add_cmp_diff(self, ov: &mut RelOverlay, eff: CmpKind, a: NodeId, b: NodeId) -> Option<()> {
        if self.eval_rel_cmp(ov, eff, a, b) == Some(false) {
            return None;
        }
        let ((ra, oa), (rb, ob)) = (self.decompose(ov, a), self.decompose(ov, b));
        self.add_rel_bound(ov, eff, ra, rb, ob - oa)?;
        for (sub_node, k_opt, rel_eff) in [
            (a, self.get(ov, b).is_const(), eff),
            (b, self.get(ov, a).is_const(), eff.flip()),
        ] {
            if let (Op::Sub(x, y) | Op::WrapSub(x, y), Some(k)) = (self.prog.nodes[sub_node], k_opt) {
                if !self.get(ov, x).eval_add_sub(self.get(ov, y), true).1 {
                    let ((rx, ox), (ry, oy)) = (self.decompose(ov, x), self.decompose(ov, y));
                    self.add_rel_bound(ov, rel_eff, rx, ry, i128::from(k) - (ox - oy))?;
                }
            }
        }
        Some(())
    }
    fn tighten(self, ov: &mut RelOverlay, id: NodeId, bound: Domain) -> Option<()> {
        let r = uf_find(self.uf, id);
        let next = self.get(ov, r).try_meet(bound)?;
        ov.doms.insert(r, next);
        match self.prog.nodes[id] {
            Op::BoundsCheck { idx, .. } | Op::DynBoundsCheck(idx, _) => self.tighten(ov, idx, bound)?,
            Op::BitAnd(x, m_id) => {
                if let (Some(m), Some(rv)) = (self.get(ov, m_id).is_const(), next.is_const()) {
                    if m > 0 && m < 64 && ((m + 1) & m) == 0 && rv >= 0 && rv <= m {
                        let dx = self.get(ov, x);
                        self.tighten(ov, x, Domain::congruent(dx.lo, dx.hi, m + 1, rv))?;
                    }
                }
            }
            Op::Rem(x, d_id) => {
                if let (Some(d), Some(rv)) = (self.get(ov, d_id).is_const(), next.is_const()) {
                    if d > 1 && d <= i64::MAX / 2 {
                        if rv <= -d || rv >= d {
                            return None;
                        }
                        let dx = self.get(ov, x);
                        let (lo, hi, rem) = if rv > 0 {
                            (dx.lo.max(rv), dx.hi, rv)
                        } else if rv < 0 {
                            (dx.lo, dx.hi.min(rv), d + rv)
                        } else {
                            (dx.lo, dx.hi, 0)
                        };
                        if lo > hi {
                            return None;
                        }
                        self.tighten(ov, x, Domain::congruent(lo, hi, d, rem))?;
                    }
                }
            }
            _ => {}
        }
        Some(())
    }
    fn merge_branch(self, ov: &mut RelOverlay, r1: Option<RelOverlay>, r2: Option<RelOverlay>) -> Option<()> {
        *ov = match (r1, r2) {
            (None, None) => return None,
            (Some(e), None) | (None, Some(e)) => e,
            (Some(a), Some(b)) => join_rel(self.base, a, b),
        };
        Some(())
    }
    fn apply(self, g: NodeId, pol: bool, ov: &mut RelOverlay, depth: u8) -> Option<()> {
        if depth > 16 {
            return Some(());
        }
        let dg = self.get(ov, g);
        if (pol && dg.is_const() == Some(0)) || (!pol && !dg.contains(0)) {
            return None;
        }
        if !pol {
            self.tighten(ov, g, Domain::exact(0))?;
        } else if dg.lo == 0 {
            self.tighten(ov, g, Domain::range(1, i64::MAX))?;
        } else if dg.hi == 0 {
            self.tighten(ov, g, Domain::range(i64::MIN, -1))?;
        }
        match self.prog.nodes[g] {
            Op::Cmp(k, a, b) => {
                let (eff, da, db) = (if pol { k } else { k.negate() }, self.get(ov, a), self.get(ov, b));
                match (eff, da.is_const(), db.is_const()) {
                    (CmpKind::Eq | CmpKind::Ne, _, Some(0)) => {
                        self.apply(a, eff == CmpKind::Ne, ov, depth + 1)?;
                        if matches!(
                            self.prog.nodes[a],
                            Op::Sub(_, _) | Op::WrapSub(_, _) | Op::Add(_, _) | Op::WrapAdd(_, _)
                        ) {
                            self.add_cmp_diff(ov, eff, a, b)?;
                        }
                        return Some(());
                    }
                    (CmpKind::Eq | CmpKind::Ne, Some(0), _) => {
                        self.apply(b, eff == CmpKind::Ne, ov, depth + 1)?;
                        if matches!(
                            self.prog.nodes[b],
                            Op::Sub(_, _) | Op::WrapSub(_, _) | Op::Add(_, _) | Op::WrapAdd(_, _)
                        ) {
                            self.add_cmp_diff(ov, eff, a, b)?;
                        }
                        return Some(());
                    }
                    _ => {
                        self.tighten(ov, a, cmp_bound(eff, da, db)?)?;
                        self.tighten(ov, b, cmp_bound(eff.flip(), db, da)?)?;
                        self.add_cmp_diff(ov, eff, a, b)?;
                    }
                }
            }
            Op::BitAnd(a, b) if pol => {
                self.apply(a, true, ov, depth + 1)?;
                self.apply(b, true, ov, depth + 1)?;
            }
            Op::BitOr(a, b) if !pol => {
                self.apply(a, false, ov, depth + 1)?;
                self.apply(b, false, ov, depth + 1)?;
            }
            Op::Select { cond, t_val, f_val } => self.apply_select(cond, t_val, f_val, pol, ov, depth + 1)?,
            Op::BitOr(a, b) | Op::BitAnd(a, b) => {
                let (mut e1, mut e2) = (ov.clone(), ov.clone());
                let (r1, r2) = (
                    self.apply(a, pol, &mut e1, depth + 1).map(|()| e1),
                    self.apply(b, pol, &mut e2, depth + 1).map(|()| e2),
                );
                self.merge_branch(ov, r1, r2)?;
            }
            _ => {}
        }
        Some(())
    }
    fn apply_select(
        self,
        cond: NodeId,
        t_val: NodeId,
        f_val: NodeId,
        pol: bool,
        ov: &mut RelOverlay,
        depth: u8,
    ) -> Option<()> {
        let (dt, df) = (self.get(ov, t_val), self.get(ov, f_val));
        if (pol && df.is_const() == Some(0)) || (!pol && !df.contains(0)) {
            self.apply(cond, true, ov, depth)?;
            self.apply(t_val, pol, ov, depth)?;
        } else if (pol && dt.is_const() == Some(0)) || (!pol && !dt.contains(0)) {
            self.apply(cond, false, ov, depth)?;
            self.apply(f_val, pol, ov, depth)?;
        } else {
            let (mut e1, mut e2) = (ov.clone(), ov.clone());
            let r1 = self
                .apply(cond, true, &mut e1, depth)
                .and_then(|()| self.apply(t_val, pol, &mut e1, depth))
                .map(|()| e1);
            let r2 = self
                .apply(cond, false, &mut e2, depth)
                .and_then(|()| self.apply(f_val, pol, &mut e2, depth))
                .map(|()| e2);
            self.merge_branch(ov, r1, r2)?;
        }
        Some(())
    }
}
fn cmp_bound(eff: CmpKind, lhs: Domain, rhs: Domain) -> Option<Domain> {
    match eff {
        CmpKind::Eq => Some(rhs),
        CmpKind::Ne => match rhs.is_const() {
            Some(k) if lhs.lo == k => k.checked_add(1).map(|lo| Domain::range(lo, i64::MAX)),
            Some(k) if lhs.hi == k => k.checked_sub(1).map(|hi| Domain::range(i64::MIN, hi)),
            _ => Some(Domain::top()),
        },
        CmpKind::Lt => rhs.hi.checked_sub(1).map(|hi| Domain::range(i64::MIN, hi)),
        CmpKind::Le => Some(Domain::range(i64::MIN, rhs.hi)),
        CmpKind::Gt => rhs.lo.checked_add(1).map(|lo| Domain::range(lo, i64::MAX)),
        CmpKind::Ge => Some(Domain::range(rhs.lo, i64::MAX)),
    }
}
fn join_envs(base: &[Domain], a: BTreeMap<usize, Domain>, b: BTreeMap<usize, Domain>) -> BTreeMap<usize, Domain> {
    let mut out = BTreeMap::new();
    for (&k, &da) in &a {
        let fallback = base.get(k).copied().unwrap_or_else(Domain::top);
        out.insert(k, da.join(b.get(&k).copied().unwrap_or(fallback)));
    }
    for (&k, &db) in &b {
        if !out.contains_key(&k) {
            let fallback = base.get(k).copied().unwrap_or_else(Domain::top);
            out.insert(k, fallback.join(db));
        }
    }
    out
}
fn join_rel(base: &[Domain], a: RelOverlay, b: RelOverlay) -> RelOverlay {
    let mut diffs = BTreeMap::new();
    for (k, wa) in a.diffs {
        if let Some(&wb) = b.diffs.get(&k) {
            diffs.insert(k, wa.max(wb));
        }
    }
    RelOverlay {
        doms: join_envs(base, a.doms, b.doms),
        diffs,
    }
}
fn refine_guard_rel(prog: &Program, g: NodeId, pol: bool, base: &[Domain], uf: &[usize]) -> Option<RelOverlay> {
    let mut ov = RelOverlay::default();
    GuardCtx { prog, base, uf }.apply(g, pol, &mut ov, 0)?;
    Some(ov)
}
/// Non-contaminating read-only path-refined domain overlay (`None` = algebraically dead branch).
pub fn refine_guard_env(
    prog: &Program,
    g: NodeId,
    pol: bool,
    base: &[Domain],
    uf: &[usize],
) -> Option<BTreeMap<usize, Domain>> {
    refine_guard_rel(prog, g, pol, base, uf).map(|ov| ov.doms)
}
#[derive(Default)]
struct CheckAcc {
    proven: usize,
    uncertain: Option<VerifyError>,
}
impl CheckAcc {
    fn mark(&mut self, e: VerifyError) {
        if self.uncertain.is_none() {
            self.uncertain = Some(e);
        }
    }
    fn idx(&mut self, node: NodeId, d: Domain, limit: usize) -> Result<(), VerifyError> {
        let lim = limit as i128;
        if limit == 0 || d.hi < 0 || i128::from(d.lo) >= lim {
            return Err(VerifyError::OutOfBounds {
                node,
                idx_lo: d.lo,
                idx_hi: d.hi,
                limit,
            });
        }
        if d.lo >= 0 && i128::from(d.hi) < lim {
            self.proven += 1;
        } else {
            self.mark(VerifyError::OutOfBounds {
                node,
                idx_lo: d.lo,
                idx_hi: d.hi,
                limit,
            });
        }
        Ok(())
    }
    fn slot_init(&mut self, node: NodeId, buf: u8, d: Domain, bs: &BufInitState) -> Result<(), VerifyError> {
        if bs.st.all_init {
            self.proven += 1;
            return Ok(());
        }
        let lim = bs.st.len as i128;
        let (lo_c, hi_c) = (i128::from(d.lo).max(0), i128::from(d.hi).min(lim.saturating_sub(1)));
        if lo_c > hi_c {
            return Ok(());
        }
        let err = || VerifyError::UninitializedRead {
            node,
            buf,
            idx_lo: d.lo,
            idx_hi: d.hi,
        };
        if let Some(c) = d.is_const() {
            return if bs.is_init(c as usize) {
                self.proven += 1;
                Ok(())
            } else if bs.may_init.is_some_and(|m| m.contains(c)) {
                self.mark(err());
                Ok(())
            } else {
                Err(err())
            };
        }
        let (start, end, mut any_init, mut all_init) = (lo_c as usize, hi_c as usize, false, true);
        if end - start <= 256 {
            for s in start..=end {
                if i64::try_from(s).is_ok_and(|sv| d.contains(sv)) {
                    if bs.is_init(s) {
                        any_init = true;
                    } else {
                        all_init = false;
                    }
                }
            }
        } else {
            all_init = false;
            any_init = (start..end.min(64)).any(|s| d.contains(s as i64) && bs.st.is_slot_init(s))
                || bs
                    .hi_init
                    .range(start.max(64)..=end)
                    .any(|&s| i64::try_from(s).is_ok_and(|sv| d.contains(sv)));
        }
        let in_b = d.lo >= 0 && i128::from(d.hi) < lim;
        if all_init && in_b {
            self.proven += 1;
        } else if !any_init && !bs.may_init.is_some_and(|m| m.lo <= d.hi && d.lo <= m.hi) && in_b {
            return Err(err());
        } else {
            self.mark(err());
        }
        Ok(())
    }
}
struct BufInitState {
    st: AllocState,
    may_dead: bool,
    may_realloc: bool,
    written_ec: BTreeSet<usize>,
    hi_init: BTreeSet<usize>,
    may_init: Option<Domain>,
}
impl BufInitState {
    fn from_buf(buf: &BufSpec) -> Self {
        Self {
            st: AllocState::from_buf(buf),
            may_dead: false,
            may_realloc: false,
            written_ec: BTreeSet::new(),
            hi_init: BTreeSet::new(),
            may_init: None,
        }
    }
    fn reset_init(&mut self) {
        self.written_ec.clear();
        self.hi_init.clear();
        self.may_init = None;
    }
    fn is_init(&self, s: usize) -> bool {
        self.st.is_slot_init(s) || self.hi_init.contains(&s)
    }
}
fn calc_su(uniq: &[usize], su: &[usize]) -> usize {
    let mut w: Vec<usize> = uniq.iter().map(|&k| su[k]).collect();
    w.sort_unstable_by(|a, b| b.cmp(a));
    w.into_iter().enumerate().map(|(j, s)| s + j).max().unwrap_or(1).max(1)
}
fn apply_egraph_rules(nodes: &[IrOp], uf: &mut [usize], doms: &mut [Domain], id: usize, canon: IrOp) {
    match canon {
        Op::Sub(a, b) | Op::WrapSub(a, b) => {
            if a == b {
                let r = uf_find(uf, id);
                doms[r] = doms[r].meet(Domain::exact(0));
            }
            if let Op::Add(x, y) | Op::WrapAdd(x, y) = nodes[a] {
                let (rx, ry) = (uf_find(uf, x), uf_find(uf, y));
                if ry == b {
                    uf_union(uf, doms, id, rx);
                } else if rx == b {
                    uf_union(uf, doms, id, ry);
                }
            }
        }
        Op::Add(a, b) | Op::WrapAdd(a, b) => {
            if let Op::Sub(x, y) | Op::WrapSub(x, y) = nodes[a] {
                if uf_find(uf, y) == b {
                    uf_union(uf, doms, id, uf_find(uf, x));
                }
            }
            if let (Op::Mul(a1, c1), Op::Mul(a2, c2)) = (nodes[a], nodes[b]) {
                let (rc1, rc2) = (uf_find(uf, c1), uf_find(uf, c2));
                if rc1 == rc2 {
                    let r = uf_find(uf, id);
                    doms[r] = doms[r].meet(
                        doms[uf_find(uf, a1)]
                            .eval_add_sub(doms[uf_find(uf, a2)], false)
                            .0
                            .eval_mul(doms[rc1])
                            .0,
                    );
                }
            }
        }
        Op::BitXor(a, b) if a == b => {
            let r = uf_find(uf, id);
            doms[r] = doms[r].meet(Domain::exact(0));
        }
        Op::BitAnd(a, b) | Op::BitOr(a, b) if a == b => uf_union(uf, doms, id, a),
        Op::Shr(a, s) => {
            if let Op::Shl(x, s0) = nodes[a] {
                let rx = uf_find(uf, x);
                if s0 == s && s < 63 && doms[rx].is_nonneg() && ((doms[rx].hi as u128) << s) <= i64::MAX as u128 {
                    uf_union(uf, doms, id, rx);
                }
            }
        }
        Op::Div(a, b) => {
            if let (Op::Mul(x, c), Some(cv)) = (nodes[a], doms[b].is_const()) {
                let (rx, rc) = (uf_find(uf, x), uf_find(uf, c));
                if cv > 0 && doms[rc].is_const() == Some(cv) && !doms[rx].eval_mul(Domain::exact(cv)).1 {
                    uf_union(uf, doms, id, rx);
                }
            }
        }
        Op::Tzcnt(a, bits) => {
            if let Op::BitOr(x, y) = nodes[a] {
                for opnd in [x, y] {
                    if let Some(c) = doms[uf_find(uf, opnd)].is_const() {
                        let r = uf_find(uf, id);
                        let max_tz = (c as u64).trailing_zeros().min(u32::from(bits));
                        doms[r] = doms[r].meet(Domain::range(0, i64::from(max_tz)));
                    }
                }
            }
        }
        _ => {}
    }
}
struct MemDomState {
    gens: Vec<(u32, bool)>,
    bg: Vec<Option<Domain>>,
    exact: Vec<BTreeMap<i64, Domain>>,
}
impl MemDomState {
    fn new(bufs: &[BufSpec]) -> Self {
        Self {
            gens: vec![(1, true); bufs.len()],
            bg: bufs.iter().map(|b| b.pre_init.then_some(b.elem_domain)).collect(),
            exact: vec![BTreeMap::new(); bufs.len()],
        }
    }
    fn havoc_buf(&mut self, bi: usize, elem_dom: Domain) {
        let mut acc = self.bg[bi].map_or(elem_dom, |cur| cur.join(elem_dom));
        for &sd in self.exact[bi].values() {
            acc = acc.join(sd);
        }
        self.exact[bi].clear();
        self.bg[bi] = Some(acc);
    }
    fn eval(
        &mut self,
        bufs: &[BufSpec],
        op: IrOp,
        certain: bool,
        d_at: impl Fn(NodeId) -> Domain,
        pdoms: &[Domain],
    ) -> Domain {
        match op {
            Op::Alloc { buf, .. } => {
                let bi = usize::from(buf);
                if !certain {
                    self.havoc_buf(bi, bufs[bi].elem_domain);
                    return Domain::range(1, i64::MAX);
                }
                let (g, alive) = &mut self.gens[bi];
                *g = g.wrapping_add(1);
                *alive = true;
                self.bg[bi] = None;
                self.exact[bi].clear();
                Domain::exact(i64::from(*g))
            }
            Op::Free(buf) => {
                let bi = usize::from(buf);
                if certain {
                    let (g, alive) = &mut self.gens[bi];
                    if *alive {
                        *g = g.wrapping_add(1);
                        *alive = false;
                    }
                    self.bg[bi] = None;
                    self.exact[bi].clear();
                } else {
                    self.havoc_buf(bi, bufs[bi].elem_domain);
                }
                Domain::exact(0)
            }
            Op::Store { buf, idx, val } => {
                let (bi, idom, vd) = (usize::from(buf), d_at(idx), d_at(val));
                if let Some(c) = idom.is_const() {
                    let nv = if certain {
                        vd
                    } else {
                        self.exact[bi]
                            .get(&c)
                            .copied()
                            .or(self.bg[bi])
                            .map_or(vd, |x| x.join(vd))
                    };
                    self.exact[bi].insert(c, nv);
                } else {
                    if certain {
                        for &sd in self.exact[bi].values() {
                            self.bg[bi] = Some(self.bg[bi].map_or(sd, |cur| cur.join(sd)));
                        }
                        self.exact[bi].clear();
                    }
                    self.bg[bi] = Some(self.bg[bi].map_or(vd, |cur| cur.join(vd)));
                }
                vd
            }
            Op::Load { buf, idx } => {
                let (bi, idom) = (usize::from(buf), d_at(idx));
                if let Some(c) = idom.is_const() {
                    return self.exact[bi]
                        .get(&c)
                        .copied()
                        .or(self.bg[bi])
                        .unwrap_or(bufs[bi].elem_domain);
                }
                let mut acc = self.bg[bi];
                for (&slot, &sd) in &self.exact[bi] {
                    if idom.contains(slot) {
                        acc = Some(acc.map_or(sd, |cur| cur.join(sd)));
                    }
                }
                acc.unwrap_or(bufs[bi].elem_domain)
            }
            Op::Mul(a, b) if a == b => d_at(a).eval_square().0,
            Op::WrapMul(a, b) if a == b => {
                let (sq, ov) = d_at(a).eval_square();
                if ov {
                    Domain::top()
                } else {
                    sq
                }
            }
            Op::Cmp(k, a, b) if a == b => {
                Domain::exact(i64::from(matches!(k, CmpKind::Eq | CmpKind::Le | CmpKind::Ge)))
            }
            _ => op.eval_dom(d_at, |p| pdoms[usize::from(p)], |b| bufs[usize::from(b)].elem_domain),
        }
    }
}
fn check_mem_op(
    id: NodeId,
    op: IrOp,
    certain: bool,
    d_at: &impl Fn(NodeId) -> Domain,
    uf: &[usize],
    bstates: &mut [BufInitState],
    acc: &mut CheckAcc,
) -> Result<(), VerifyError> {
    match op {
        Op::Alloc { buf, len } => {
            let bs = &mut bstates[usize::from(buf)];
            if certain {
                bs.st.alloc(len);
                bs.may_dead = false;
                bs.may_realloc = false;
                bs.reset_init();
                acc.proven += 1;
            } else {
                if !bs.st.alive {
                    bs.st.alive = true;
                    bs.may_dead = true;
                }
                if (bs.st.all_init || bs.st.init_mask != 0 || !bs.hi_init.is_empty() || !bs.written_ec.is_empty())
                    && bs.st.len > 0
                {
                    let span = Domain::range(0, i64::try_from(bs.st.len - 1).unwrap_or(i64::MAX));
                    bs.may_init = Some(bs.may_init.map_or(span, |cur| cur.join(span)));
                }
                bs.st.all_init = false;
                bs.st.init_mask = 0;
                bs.written_ec.clear();
                bs.hi_init.clear();
                bs.st.len = bs.st.len.min(len);
                bs.may_realloc = true;
            }
        }
        Op::Free(buf) => {
            let bs = &mut bstates[usize::from(buf)];
            if !bs.st.alive {
                return Err(VerifyError::DoubleFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            if bs.may_dead {
                acc.mark(VerifyError::DoubleFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            if certain {
                let _ = bs.st.free();
                bs.may_dead = false;
                bs.may_realloc = false;
                bs.reset_init();
                acc.proven += 1;
            } else {
                bs.may_dead = true;
            }
        }
        Op::CheckGen { buf, expected } => {
            let (bs, de) = (&bstates[usize::from(buf)], d_at(expected));
            if !bs.st.alive || (!bs.may_realloc && !de.contains(i64::from(bs.st.generation))) {
                return Err(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            if !bs.may_dead && !bs.may_realloc && de.is_const() == Some(i64::from(bs.st.generation)) {
                acc.proven += 1;
            } else {
                acc.mark(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
        }
        Op::Load { buf, idx } => {
            let (bs, di) = (&bstates[usize::from(buf)], d_at(idx));
            if !bs.st.alive {
                return Err(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            if bs.may_dead {
                acc.mark(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            acc.idx(id, di, bs.st.len)?;
            if bs.written_ec.contains(&uf_find(uf, idx)) {
                acc.proven += 1;
            } else {
                acc.slot_init(id, buf, di, bs)?;
            }
        }
        Op::Store { buf, idx, .. } => {
            let (bs, di) = (&mut bstates[usize::from(buf)], d_at(idx));
            if !bs.st.alive {
                return Err(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            if bs.may_dead {
                acc.mark(VerifyError::UseAfterFree {
                    node: id,
                    buf,
                    generation: bs.st.generation,
                });
            }
            acc.idx(id, di, bs.st.len)?;
            if certain {
                if let Some(c) = di.is_const().filter(|&c| c >= 0 && (c as usize) < bs.st.len) {
                    let s = c as usize;
                    if s < 64 {
                        bs.st.mark_init(s);
                    } else {
                        bs.hi_init.insert(s);
                    }
                } else {
                    bs.may_init = Some(bs.may_init.map_or(di, |cur| cur.join(di)));
                }
                bs.written_ec.insert(uf_find(uf, idx));
            } else {
                bs.may_init = Some(bs.may_init.map_or(di, |cur| cur.join(di)));
            }
        }
        _ => {}
    }
    Ok(())
}
fn check_arith_op(
    id: NodeId,
    op: IrOp,
    d_at: &impl Fn(NodeId) -> Domain,
    gctx: GuardCtx<'_>,
    ov: &RelOverlay,
    acc: &mut CheckAcc,
) -> Result<(), VerifyError> {
    match op {
        Op::BoundsCheck { idx, limit } => acc.idx(id, d_at(idx), limit)?,
        Op::DynBoundsCheck(idx, len) => {
            let (di, dl) = (d_at(idx), d_at(len));
            if dl.hi <= 0 || di.hi < 0 || di.lo >= dl.hi || gctx.diff_ub(ov, len, idx) <= 0 {
                return Err(VerifyError::OutOfBounds {
                    node: id,
                    idx_lo: di.lo,
                    idx_hi: di.hi,
                    limit: dl.hi.max(0) as usize,
                });
            }
            if di.lo >= 0 && (di.hi < dl.lo || gctx.diff_ub(ov, idx, len) <= -1) {
                acc.proven += 1;
            } else {
                acc.mark(VerifyError::OutOfBounds {
                    node: id,
                    idx_lo: di.lo,
                    idx_hi: di.hi,
                    limit: dl.hi.max(0) as usize,
                });
            }
        }
        Op::PanicIfZero(cond, tag) => {
            let rel_ok = gctx.eval_rel_bool(ov, cond, 0);
            let mk_err = || {
                if tag == 5 {
                    VerifyError::Utf8CharBoundary {
                        detail: format!("node {id}: unchecked &str slice at unproven UTF-8 char boundary"),
                    }
                } else {
                    VerifyError::ExplicitPanic { node: id }
                }
            };
            if rel_ok == Some(false) {
                return Err(mk_err());
            }
            if rel_ok == Some(true) {
                acc.proven += 1;
            } else {
                acc.mark(mk_err());
            }
        }
        Op::Add(a, b) | Op::Sub(a, b) => {
            if d_at(a).eval_add_sub(d_at(b), matches!(op, Op::Sub(_, _))).1 {
                acc.mark(VerifyError::IntOverflow { node: id });
            } else {
                acc.proven += 1;
            }
        }
        Op::Mul(a, b) => {
            if if uf_find(gctx.uf, a) == uf_find(gctx.uf, b) {
                d_at(a).eval_square().1
            } else {
                d_at(a).eval_mul(d_at(b)).1
            } {
                acc.mark(VerifyError::IntOverflow { node: id });
            } else {
                acc.proven += 1;
            }
        }
        Op::Div(a, b) | Op::Rem(a, b) => {
            let (da, db) = (d_at(a), d_at(b));
            if db.is_const() == Some(0) || (da.is_const() == Some(i64::MIN) && db.is_const() == Some(-1)) {
                return Err(VerifyError::DivByZero { node: id });
            }
            if da.eval_div_rem(db, matches!(op, Op::Rem(_, _))).1 {
                acc.mark(VerifyError::DivByZero { node: id });
            } else {
                acc.proven += 1;
            }
        }
        Op::Shl(_, s) | Op::Shr(_, s) => {
            if s >= 64 {
                return Err(VerifyError::ShiftOverflow {
                    node: id,
                    lo: i64::from(s),
                    hi: i64::from(s),
                });
            } else {
                acc.proven += 1;
            }
        }
        Op::ShlVar(_, b) | Op::ShrVar(_, b) => {
            let db = d_at(b);
            if db.hi < 0 || db.lo >= 64 {
                return Err(VerifyError::ShiftOverflow {
                    node: id,
                    lo: db.lo,
                    hi: db.hi,
                });
            }
            if db.lo >= 0 && db.hi < 64 {
                acc.proven += 1;
            } else {
                acc.mark(VerifyError::ShiftOverflow {
                    node: id,
                    lo: db.lo,
                    hi: db.hi,
                });
            }
        }
        _ => {}
    }
    Ok(())
}
impl Program {
    #[must_use]
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            bufs: Vec::new(),
            param_domains: Vec::new(),
            param_names: Vec::new(),
            nodes: Vec::new(),
            node_guards: Vec::new(),
            outputs: Vec::new(),
            simd_lanes: 8,
            check_reg_budget: true,
        }
    }
    fn push_buf_spec(&mut self, mut spec: BufSpec) -> u8 {
        let id = u8::try_from(self.bufs.len()).unwrap_or(u8::MAX);
        spec.id = id;
        self.bufs.push(spec);
        id
    }
    pub fn add_buf(
        &mut self,
        name: impl Into<String>,
        len: usize,
        mutable: bool,
        region: u16,
        offset: usize,
        elem_domain: Domain,
    ) -> u8 {
        self.push_buf_spec(BufSpec {
            id: 0,
            name: name.into(),
            len,
            mutable,
            region,
            offset,
            elem_domain,
            pre_init: true,
        })
    }
    pub fn add_uninit_buf(
        &mut self,
        name: impl Into<String>,
        len: usize,
        mutable: bool,
        region: u16,
        offset: usize,
        elem_domain: Domain,
    ) -> u8 {
        self.push_buf_spec(BufSpec {
            id: 0,
            name: name.into(),
            len,
            mutable,
            region,
            offset,
            elem_domain,
            pre_init: false,
        })
    }
    pub fn add_param(&mut self, domain: Domain) -> NodeId {
        let pid = self.param_domains.len();
        self.add_named_param(format!("p{pid}"), domain)
    }
    pub fn add_named_param(&mut self, name: impl Into<String>, domain: Domain) -> NodeId {
        let next = self.param_domains.len();
        self.param_domains.push(domain);
        self.param_names.push(name.into());
        self.push(Op::Param(u8::try_from(next).unwrap_or(u8::MAX)))
    }
    pub fn push(&mut self, op: IrOp) -> NodeId {
        self.push_guarded(op, None)
    }
    pub fn push_guarded(&mut self, op: IrOp, guard: Option<(NodeId, bool)>) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(op);
        self.node_guards.push(guard);
        id
    }
    #[must_use]
    pub fn guard_of(&self, id: NodeId) -> Option<(NodeId, bool)> {
        self.node_guards.get(id).copied().flatten()
    }
    pub fn add_output(&mut self, id: NodeId) {
        self.outputs.push(id);
    }
    pub fn validate(&self) -> Result<(), VerifyError> {
        if self.param_domains.len() > 256 {
            return Err(VerifyError::InvalidParam(u8::MAX));
        }
        if self.bufs.len() > 256 {
            return Err(VerifyError::InvalidBuffer(u8::MAX));
        }
        if self.node_guards.len() != self.nodes.len() {
            return Err(VerifyError::InvalidNode(self.nodes.len()));
        }
        for (pid, &d) in self.param_domains.iter().enumerate() {
            if d.tighten().is_none() {
                return Err(VerifyError::InvalidParam(pid as u8));
            }
        }
        for (bi, b) in self.bufs.iter().enumerate() {
            if usize::from(b.id) != bi || b.elem_domain.tighten().is_none() {
                return Err(VerifyError::InvalidBuffer(b.id));
            }
        }
        self.check_noalias()?;
        for (id, &op) in self.nodes.iter().enumerate() {
            let (kids, cnt) = op.children();
            for &k in &kids[..cnt] {
                if k >= id {
                    return Err(VerifyError::InvalidNode(k));
                }
            }
            if let Some((g, _)) = self.guard_of(id) {
                if g >= id {
                    return Err(VerifyError::InvalidNode(g));
                }
            }
            match op {
                Op::Param(p) if usize::from(p) >= self.param_domains.len() => {
                    return Err(VerifyError::InvalidParam(p))
                }
                Op::Load { buf, .. } | Op::CheckGen { buf, .. } if usize::from(buf) >= self.bufs.len() => {
                    return Err(VerifyError::InvalidBuffer(buf))
                }
                Op::Store { buf, .. } | Op::Alloc { buf, .. } | Op::Free(buf)
                    if !self
                        .bufs
                        .get(usize::from(buf))
                        .ok_or(VerifyError::InvalidBuffer(buf))?
                        .mutable =>
                {
                    return Err(VerifyError::WriteToReadOnly { buf })
                }
                _ => {}
            }
        }
        for &o in &self.outputs {
            if o >= self.nodes.len() {
                return Err(VerifyError::InvalidNode(o));
            }
        }
        Ok(())
    }
    pub fn check_noalias(&self) -> Result<(), VerifyError> {
        let mut max_lens: Vec<usize> = self.bufs.iter().map(|b| b.len).collect();
        for &op in &self.nodes {
            if let Op::Alloc { buf, len } = op {
                if let Some(m) = max_lens.get_mut(usize::from(buf)) {
                    *m = (*m).max(len);
                }
            }
        }
        for (i, a) in self.bufs.iter().enumerate() {
            let m_i = max_lens.get(i).copied().unwrap_or(a.len);
            if a.offset.checked_add(m_i).is_none() {
                return Err(VerifyError::NoAliasViolation {
                    buf_a: a.id,
                    buf_b: a.id,
                    region: a.region,
                });
            }
            for (off, b) in self.bufs[i + 1..].iter().enumerate() {
                let m_j = max_lens.get(i + 1 + off).copied().unwrap_or(b.len);
                if a.region == b.region
                    && (a.mutable || b.mutable)
                    && (a.offset as u128) < (b.offset as u128) + (m_j as u128)
                    && (b.offset as u128) < (a.offset as u128) + (m_i as u128)
                {
                    return Err(VerifyError::NoAliasViolation {
                        buf_a: a.id,
                        buf_b: b.id,
                        region: a.region,
                    });
                }
            }
        }
        Ok(())
    }
    fn infer_domains_with_uf(&self, pdoms: &[Domain]) -> (Vec<Domain>, Vec<usize>) {
        type CseMemo = BTreeMap<(Option<(usize, bool)>, IrOp), usize>;
        let (n, mut mem) = (self.nodes.len(), MemDomState::new(&self.bufs));
        let (mut uf, mut doms, mut memo): (Vec<usize>, Vec<Domain>, CseMemo) =
            ((0..n).collect(), vec![Domain::top(); n], BTreeMap::new());
        for (id, &op) in self.nodes.iter().enumerate() {
            let (g_raw, canon) = (self.guard_of(id), op.map_ids(|k| uf_find(&uf, k)));
            let (overlay, certain) = match g_raw {
                None => (Some(RelOverlay::default()), true),
                Some((g, pol)) => {
                    let dg = doms[uf_find(&uf, g)];
                    (
                        refine_guard_rel(self, g, pol, &doms, &uf),
                        if pol { !dg.contains(0) } else { dg.is_const() == Some(0) },
                    )
                }
            };
            let Some(ov) = overlay else {
                continue;
            };
            doms[id] = mem.eval(&self.bufs, canon, certain, |k| env_dom(&ov.doms, &doms, &uf, k), pdoms);
            if let Op::Select { cond, t_val, f_val } = canon {
                if g_raw.is_none() {
                    let dc = env_dom(&ov.doms, &doms, &uf, cond);
                    if t_val == f_val || !dc.contains(0) {
                        uf_union(&mut uf, &mut doms, id, t_val);
                    } else if dc.is_const() == Some(0) {
                        uf_union(&mut uf, &mut doms, id, f_val);
                    }
                }
                if let Some((is_min, a, b)) = classify_min_max(&self.nodes, &uf, cond, t_val, f_val) {
                    let (da, db) = (env_dom(&ov.doms, &doms, &uf, a), env_dom(&ov.doms, &doms, &uf, b));
                    let r = uf_find(&uf, id);
                    doms[r] = doms[r].meet(if is_min {
                        Domain::range(da.lo.min(db.lo), da.hi.min(db.hi))
                    } else {
                        Domain::range(da.lo.max(db.lo), da.hi.max(db.hi))
                    });
                }
            }
            if g_raw.is_none() {
                if canon.is_pure() && !matches!(canon, Op::PanicIfZero(_, _)) {
                    let prev = *memo.entry((None, canon)).or_insert(id);
                    if prev != id {
                        uf_union(&mut uf, &mut doms, prev, id);
                    }
                }
                apply_egraph_rules(&self.nodes, &mut uf, &mut doms, id, canon);
                if canon.is_pure()
                    && !matches!(
                        canon,
                        Op::BoundsCheck { .. } | Op::DynBoundsCheck(_, _) | Op::PanicIfZero(_, _)
                    )
                {
                    if let Some(c) = doms[uf_find(&uf, id)].is_const() {
                        let prev = *memo.entry((None, Op::Const(c))).or_insert(id);
                        if prev != id {
                            uf_union(&mut uf, &mut doms, prev, id);
                        }
                    }
                }
            } else if canon.is_pure()
                && !matches!(
                    canon,
                    Op::BoundsCheck { .. } | Op::DynBoundsCheck(_, _) | Op::PanicIfZero(_, _)
                )
            {
                if let Some(&prev) = memo.get(&(None, canon)) {
                    uf[id] = uf_find(&uf, prev);
                }
            }
        }
        ((0..n).map(|i| doms[uf_find(&uf, i)]).collect(), uf)
    }
    #[must_use]
    pub fn infer_domains(&self, pdoms: &[Domain]) -> Vec<Domain> {
        if self.validate().is_err() || pdoms.len() < self.param_domains.len() {
            return Vec::new();
        }
        let canon: Vec<Domain> = pdoms.iter().map(|&d| d.canonicalize()).collect();
        self.infer_domains_with_uf(&canon).0
    }
    #[must_use]
    pub fn check_obligations(&self, pdoms: &[Domain]) -> (Vec<Domain>, ProofStatus, usize) {
        if let Err(e) = self.validate() {
            return (Vec::new(), ProofStatus::Uncertain(e), 0);
        }
        if pdoms.len() < self.param_domains.len() {
            return (
                Vec::new(),
                ProofStatus::Uncertain(VerifyError::InvalidParam(u8::try_from(pdoms.len()).unwrap_or(u8::MAX))),
                0,
            );
        }
        let mut canon = Vec::with_capacity(self.param_domains.len());
        for (pid, &d) in pdoms.iter().take(self.param_domains.len()).enumerate() {
            let Some(td) = d.tighten() else {
                return (
                    Vec::new(),
                    ProofStatus::Uncertain(VerifyError::InvalidParam(pid as u8)),
                    0,
                );
            };
            canon.push(td);
        }
        let (doms, uf) = self.infer_domains_with_uf(&canon);
        let (mut bstates, mut acc): (Vec<BufInitState>, CheckAcc) = (
            self.bufs.iter().map(BufInitState::from_buf).collect(),
            CheckAcc::default(),
        );
        let (gctx, empty_ov) = (
            GuardCtx {
                prog: self,
                base: &doms,
                uf: &uf,
            },
            RelOverlay::default(),
        );
        for (id, &op) in self.nodes.iter().enumerate() {
            let (ov, certain) = match self.guard_of(id) {
                None => (RelOverlay::default(), true),
                Some((g, pol)) => {
                    let Some(ov) = refine_guard_rel(self, g, pol, &doms, &uf) else {
                        acc.proven += 1;
                        continue;
                    };
                    (ov, gctx.eval_rel_bool(&empty_ov, g, 0) == Some(pol))
                }
            };
            let d_at = |k: NodeId| env_dom(&ov.doms, &doms, &uf, k);
            if let Err(bug) = check_mem_op(id, op, certain, &d_at, &uf, &mut bstates, &mut acc)
                .and_then(|()| check_arith_op(id, op, &d_at, gctx, &ov, &mut acc))
            {
                if certain {
                    return (doms, ProofStatus::DefiniteBug(bug), acc.proven);
                } else {
                    acc.mark(bug);
                }
            }
        }
        (
            doms,
            acc.uncertain.map_or(ProofStatus::ProvenSafe, ProofStatus::Uncertain),
            acc.proven,
        )
    }
    /// Dual-architecture live-register scheduler (x86_64 AVX2 14/16 & ARM64 AArch64 NEON 28/32).
    pub fn verify_schedule(&self, profile: ArchProfile) -> Result<ScheduleReport, VerifyError> {
        self.validate()?;
        let (n, is_imm) = (self.nodes.len(), |op: IrOp| matches!(op, Op::Const(_) | Op::Free(_)));
        let (mut reach, mut stack) = (vec![false; n], self.outputs.clone());
        if stack.is_empty() && n > 0 {
            stack.push(n - 1);
        }
        while let Some(u) = stack.pop() {
            if reach.get(u).copied().unwrap_or(true) {
                continue;
            }
            if let Some(slot) = reach.get_mut(u) {
                *slot = true;
            }
            let Some(&op_u) = self.nodes.get(u) else { continue };
            let (kids, cnt) = op_u.children();
            stack.extend_from_slice(kids.get(..cnt).unwrap_or(&[]));
            if let Some((g, _)) = self.guard_of(u) {
                stack.push(g);
            }
        }
        let (mut su, mut deps, mut cons, mut rem_uses) = (
            vec![0usize; n],
            vec![Vec::new(); n],
            vec![Vec::new(); n],
            vec![0usize; n],
        );
        for id in 0..n {
            let Some(&op_id) = self.nodes.get(id) else { continue };
            if !reach.get(id).copied().unwrap_or(false) || is_imm(op_id) {
                continue;
            }
            let (kids, cnt) = op_id.children();
            let mut uniq = Vec::new();
            for &k in kids.get(..cnt).unwrap_or(&[]) {
                let k_imm = self.nodes.get(k).copied().is_none_or(is_imm);
                if !k_imm && !uniq.contains(&k) {
                    uniq.push(k);
                }
            }
            if let Some((g, _)) = self.guard_of(id) {
                let g_imm = self.nodes.get(g).copied().is_none_or(is_imm);
                if !g_imm && !uniq.contains(&g) {
                    uniq.push(g);
                }
            }
            let su_val = calc_su(&uniq, &su);
            if let Some(slot) = su.get_mut(id) {
                *slot = su_val;
            }
            for &k in &uniq {
                if let Some(cvec) = cons.get_mut(k) {
                    cvec.push(id);
                }
                if let Some(ru) = rem_uses.get_mut(k) {
                    *ru += 1;
                }
            }
            if let Some(dslot) = deps.get_mut(id) {
                *dslot = uniq;
            }
        }
        for &o in &self.outputs {
            let Some(&op_o) = self.nodes.get(o) else { continue };
            if !is_imm(op_o) && !matches!(op_o, Op::Store { .. }) {
                if let Some(ru) = rem_uses.get_mut(o) {
                    *ru += 1;
                }
            }
        }
        let (mut rem_deps, mut ready) = (
            deps.iter().map(Vec::len).collect::<Vec<_>>(),
            Vec::new(),
        );
        for i in 0..n {
            if reach.get(i).copied().unwrap_or(false)
                && self.nodes.get(i).copied().is_some_and(|op| !is_imm(op))
                && rem_deps.get(i).copied() == Some(0)
            {
                ready.push(i);
            }
        }
        let (peak_ssa, live_nodes) = schedule_ready_wave(&deps, &cons, &su, &mut rem_uses, &mut rem_deps, &mut ready);
        let budget = profile.budget();
        let vecs_per_val = if self.simd_lanes == 0 {
            0
        } else {
            self.simd_lanes.div_ceil(budget.lanes_i64)
        };
        let (peak_gprs, peak_vecs) = (self.bufs.len() + peak_ssa, peak_ssa.saturating_mul(vecs_per_val));
        if self.check_reg_budget && (peak_gprs > budget.max_gprs || peak_vecs > budget.max_vecs) {
            return Err(VerifyError::RegisterSpill {
                profile,
                peak_gprs,
                max_gprs: budget.max_gprs,
                peak_vecs,
                max_vecs: budget.max_vecs,
            });
        }
        Ok(ScheduleReport {
            profile,
            peak_gprs,
            peak_vecs,
            live_nodes,
        })
    }
    pub fn verify_abstract(&self, profile: ArchProfile) -> Result<AbstractReport, VerifyError> {
        let schedule = self.verify_schedule(profile)?;
        let (domains, status, checks_proven) = self.check_obligations(&self.param_domains);
        Ok(AbstractReport {
            domains,
            status,
            schedule,
            checks_proven,
        })
    }
}
fn pick_best_ready(
    ready: &[NodeId],
    su: &[usize],
    deps: &[Vec<NodeId>],
    cons: &[Vec<NodeId>],
    rem_uses: &[usize],
    live: &BTreeSet<NodeId>,
) -> usize {
    let mut best_pos = 0usize;
    let mut best_key = (isize::MAX, usize::MAX, usize::MAX, usize::MAX);
    for (pos, &u) in ready.iter().enumerate() {
        let ru = rem_uses.get(u).copied().unwrap_or(0);
        let su_u = su.get(u).copied().unwrap_or(0);
        let mut kills = 0isize;
        if let Some(du) = deps.get(u) {
            for &d in du {
                if rem_uses.get(d).copied() == Some(1) {
                    kills += 1;
                }
            }
        }
        let mut any_live = false;
        if let Some(cu) = cons.get(u) {
            for &c in cu {
                if let Some(dc) = deps.get(c) {
                    for d in dc {
                        if live.contains(d) {
                            any_live = true;
                            break;
                        }
                    }
                }
                if any_live {
                    break;
                }
            }
        }
        let key = (isize::from(ru > 0) - kills, usize::from(!any_live), usize::MAX - su_u, u);
        if key < best_key {
            best_key = key;
            best_pos = pos;
        }
    }
    best_pos
}
fn schedule_ready_wave(
    deps: &[Vec<NodeId>],
    cons: &[Vec<NodeId>],
    su: &[usize],
    rem_uses: &mut [usize],
    rem_deps: &mut [usize],
    ready: &mut Vec<NodeId>,
) -> (usize, usize) {
    let (mut live, mut peak_ssa, mut live_nodes) = (BTreeSet::new(), 0usize, 0usize);
    while !ready.is_empty() {
        let best = pick_best_ready(ready, su, deps, cons, rem_uses, &live);
        let Some(&u) = ready.get(best) else { break };
        let last_r = ready.last().copied().unwrap_or(u);
        if let Some(slot) = ready.get_mut(best) {
            *slot = last_r;
        }
        ready.pop();
        live_nodes += 1;
        let ru_pos = rem_uses.get(u).copied().unwrap_or(0) > 0;
        peak_ssa = peak_ssa.max(live.len() + usize::from(ru_pos));
        if ru_pos {
            live.insert(u);
        }
        for &d in deps.get(u).map_or(&[][..], Vec::as_slice) {
            if let Some(ru) = rem_uses.get_mut(d) {
                *ru = ru.saturating_sub(1);
                if *ru == 0 {
                    live.remove(&d);
                }
            }
        }
        for &c in cons.get(u).map_or(&[][..], Vec::as_slice) {
            if let Some(rd) = rem_deps.get_mut(c) {
                *rd = rd.saturating_sub(1);
                if *rd == 0 {
                    ready.push(c);
                }
            }
        }
    }
    (peak_ssa, live_nodes)
}
