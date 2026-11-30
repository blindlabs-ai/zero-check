#![forbid(unsafe_code)]

use zero_check::catalyze::{
    audit_covenant_membrane, bucket_occupancy_exceeds_limit, check_covenant_fuses, emit_membrane_record,
    evaluate_dead_mans_switch, format_membrane_report, horizontal_lane_mismatch, parse_membrane_record,
    silicon_drift_exceeds_15pct, CovenantVerdict, MembraneKind, COVENANT_MAX_MANUAL_WAVES,
    FUSE_A_MANUAL_WAVE_CAP, FUSE_B_ALPHABET_SKEW, FUSE_C_SILICON_DRIFT,
};
use zero_check::perf_lint::{all_supported_cpu_specs, optimal_lanes_for_elem_bytes, CpuProfile};

fn profile_by_name(name: &str) -> CpuProfile {
    let all = all_supported_cpu_specs().expect("load supported CPU specs");
    all.into_iter().find(|p| p.name == name).unwrap_or_else(|| panic!("missing CPU profile {name}"))
}

#[test]
fn law1_dead_mans_switch_totality_and_exact_thresholds() {
    assert_eq!(COVENANT_MAX_MANUAL_WAVES, 2);

    // Fuse A: manual_waves <= 2 is nominal; 3 trips FuseA_ManualWaveCap.
    for w in 0..=2 {
        assert_eq!(evaluate_dead_mans_switch(2000, 2000, w, 28, 28), CovenantVerdict::CovenantNominal);
        assert_eq!(check_covenant_fuses(2000, 2000, w, 28, 28), 0);
    }
    let v_fuse_a = evaluate_dead_mans_switch(2000, 2000, 3, 28, 28);
    assert_eq!(v_fuse_a, CovenantVerdict::FuseAManualWaveCap);
    assert_eq!(v_fuse_a.code(), "FuseA_ManualWaveCap");
    assert_eq!(v_fuse_a.short_code(), "FUSE-A");
    assert!(!v_fuse_a.is_nominal());
    assert_eq!(check_covenant_fuses(2000, 2000, 3, 28, 28), FUSE_A_MANUAL_WAVE_CAP);

    // Fuse B: alphabet bisimulation skew (cost_syms != wire_syms).
    let v_fuse_b = evaluate_dead_mans_switch(2000, 2000, 2, 76, 28);
    assert_eq!(v_fuse_b, CovenantVerdict::FuseBAlphabetBisimulationSkew);
    assert_eq!(v_fuse_b.code(), "FuseB_AlphabetBisimulationSkew");
    assert_eq!(v_fuse_b.short_code(), "FUSE-B");
    assert_eq!(check_covenant_fuses(2000, 2000, 2, 76, 28), FUSE_B_ALPHABET_SKEW);

    // Fuse C: exact 15.0% integer boundary at live = 2000 (2300/1700 nominal vs 2301/1699 tripped).
    assert!(!silicon_drift_exceeds_15pct(2300, 2000));
    assert!(silicon_drift_exceeds_15pct(2301, 2000));
    assert!(!silicon_drift_exceeds_15pct(1700, 2000));
    assert!(silicon_drift_exceeds_15pct(1699, 2000));

    let v_hi_ok = evaluate_dead_mans_switch(2300, 2000, 2, 28, 28);
    let v_hi_bad = evaluate_dead_mans_switch(2301, 2000, 2, 28, 28);
    let v_lo_ok = evaluate_dead_mans_switch(1700, 2000, 2, 28, 28);
    let v_lo_bad = evaluate_dead_mans_switch(1699, 2000, 2, 28, 28);
    assert_eq!(v_hi_ok, CovenantVerdict::CovenantNominal);
    assert_eq!(v_hi_bad, CovenantVerdict::FuseCSiliconCalibrationDrift);
    assert_eq!(v_lo_ok, CovenantVerdict::CovenantNominal);
    assert_eq!(v_lo_bad, CovenantVerdict::FuseCSiliconCalibrationDrift);
    assert_ne!(v_hi_ok, v_hi_bad);
    assert_ne!(v_lo_ok, v_lo_bad);
    assert_eq!(v_hi_bad.code(), "FuseC_SiliconCalibrationDrift");
    assert_eq!(v_hi_bad.short_code(), "FUSE-C");
    assert_eq!(check_covenant_fuses(2301, 2000, 2, 28, 28), FUSE_C_SILICON_DRIFT);

    // Q8 fixed-point boundary and extreme u32::MAX / zero-live checks (overflow-free).
    assert!(!silicon_drift_exceeds_15pct(115 << 8, 100 << 8));
    assert!(silicon_drift_exceeds_15pct((115 << 8) + 1, 100 << 8));
    assert!(!silicon_drift_exceeds_15pct(0, 0));
    assert!(silicon_drift_exceeds_15pct(1, 0));
    assert!(silicon_drift_exceeds_15pct(u32::MAX, 0));
    assert!(silicon_drift_exceeds_15pct(0, u32::MAX));
    assert!(!silicon_drift_exceeds_15pct(u32::MAX, u32::MAX));

    // Multi-fuse bitmask totality and deterministic A -> B -> C precedence.
    let all_mask = FUSE_A_MANUAL_WAVE_CAP | FUSE_B_ALPHABET_SKEW | FUSE_C_SILICON_DRIFT;
    assert_eq!(all_mask, 7);
    assert_eq!(check_covenant_fuses(2301, 2000, 3, 76, 28), all_mask);
    assert_eq!(evaluate_dead_mans_switch(2301, 2000, 3, 76, 28), CovenantVerdict::FuseAManualWaveCap);
    assert_eq!(
        check_covenant_fuses(2301, 2000, 2, 76, 28),
        FUSE_B_ALPHABET_SKEW | FUSE_C_SILICON_DRIFT
    );
    assert_eq!(
        evaluate_dead_mans_switch(2301, 2000, 2, 76, 28),
        CovenantVerdict::FuseBAlphabetBisimulationSkew
    );

    // Exact code <-> parse_code roundtrip.
    let verdicts = [
        CovenantVerdict::CovenantNominal,
        CovenantVerdict::FuseAManualWaveCap,
        CovenantVerdict::FuseBAlphabetBisimulationSkew,
        CovenantVerdict::FuseCSiliconCalibrationDrift,
    ];
    for v in verdicts {
        assert_eq!(CovenantVerdict::parse_code(v.code()), Some(v));
        assert_eq!(v.is_nominal(), v == CovenantVerdict::CovenantNominal);
    }
    assert_eq!(CovenantVerdict::parse_code("UnknownVerdict"), None);
}

#[test]
fn law2_membrane_bucket_occupancy_counterfactual_knockout() {
    let rome = profile_by_name("zen2_rome");
    let src_8way = r#"
struct DpScratch {
    head6: Box<[[u32; 8]; 8192]>,
}
"#;
    let src_8way_const = r#"
const HASH6_WAYS: usize = 8;
const HASH6_BUCKETS: usize = 8192;
struct DpScratch {
    head6: Box<[[u32; HASH6_WAYS]; HASH6_BUCKETS]>,
}
"#;
    let src_1way = r#"
struct DpScratch {
    head6: Box<[u32; 65536]>,
}
"#;
    let src_4way = r#"
struct DpScratch {
    head6: Box<[[u32; 4]; 16384]>,
}
"#;

    // Exact integer law boundary: 8192 * 8 * 2 = 131_072 (128 KiB).
    assert!(!bucket_occupancy_exceeds_limit(16 * 1024, 8192, 8));
    assert!(!bucket_occupancy_exceeds_limit(128 * 1024, 8192, 8));
    assert!(bucket_occupancy_exceeds_limit(128 * 1024 + 1, 8192, 8));
    assert!(bucket_occupancy_exceeds_limit(185 * 1024, 8192, 8));
    assert!(!bucket_occupancy_exceeds_limit(185 * 1024, 16384, 4));
    assert!(!bucket_occupancy_exceeds_limit(185 * 1024, 65536, 1));

    // Counterfactual corpus size knockouts on [[u32; 8]; 8192].
    let f_16k = audit_covenant_membrane(src_8way, &rome, 16 * 1024);
    let f_128k = audit_covenant_membrane(src_8way, &rome, 128 * 1024);
    let f_128k_plus1 = audit_covenant_membrane(src_8way, &rome, 128 * 1024 + 1);
    let f_185k = audit_covenant_membrane(src_8way, &rome, 185 * 1024);

    assert!(f_16k.is_empty(), "16 KiB must not trip eviction membrane");
    assert!(f_128k.is_empty(), "exact 128 KiB (2x slots) boundary must not trip");
    assert_eq!(f_128k_plus1.len(), 1, "128 KiB + 1 must trip MEMB-01");
    assert_eq!(f_185k.len(), 1, "185 KiB must trip MEMB-01");
    assert_ne!(f_16k.len(), f_185k.len());
    assert_ne!(f_128k.len(), f_128k_plus1.len());

    let hit = &f_185k[0];
    assert_eq!(hit.kind, MembraneKind::BucketEvictionShiftTax);
    assert_eq!(hit.kind.code(), "MEMB-01");
    assert_eq!(hit.symbol, "head6");
    assert_eq!(hit.observed, 8);
    assert_eq!(hit.expected, 1);
    assert!(hit.recommendation.contains("[u32; 65536]"));

    // Const-resolved variant must behave identically.
    let f_const_128k = audit_covenant_membrane(src_8way_const, &rome, 128 * 1024);
    let f_const_185k = audit_covenant_membrane(src_8way_const, &rome, 185 * 1024);
    assert!(f_const_128k.is_empty());
    assert_eq!(f_const_185k.len(), 1);
    assert_ne!(f_const_128k.len(), f_const_185k.len());
    assert_eq!(f_const_185k[0].symbol, "head6");

    // Refactoring to 1-way or 4-way clears the finding even at 185 KiB.
    let f_1way_185k = audit_covenant_membrane(src_1way, &rome, 185 * 1024);
    let f_4way_185k = audit_covenant_membrane(src_4way, &rome, 185 * 1024);
    assert!(f_1way_185k.is_empty());
    assert!(f_4way_185k.is_empty());
    assert_ne!(f_185k.len(), f_1way_185k.len());
    assert_ne!(f_185k.len(), f_4way_185k.len());
}

#[test]
fn law3_membrane_horizontal_lane_width_cpu_profile_knockout() {
    let rome = profile_by_name("zen2_rome");
    let turin = profile_by_name("zen5_turin");
    let wasm = profile_by_name("wasm32_simd128");

    // 1D power-of-two ratio law across silicon widths and element sizes.
    assert_eq!(optimal_lanes_for_elem_bytes(rome.native_pipe_bits, 4), 8);
    assert_eq!(optimal_lanes_for_elem_bytes(turin.native_pipe_bits, 4), 16);
    assert_eq!(optimal_lanes_for_elem_bytes(wasm.native_pipe_bits, 4), 4);
    assert_eq!(optimal_lanes_for_elem_bytes(rome.native_pipe_bits, 1), 32);
    assert_eq!(optimal_lanes_for_elem_bytes(turin.native_pipe_bits, 1), 64);
    assert_eq!(optimal_lanes_for_elem_bytes(wasm.native_pipe_bits, 1), 16);
    assert_eq!(optimal_lanes_for_elem_bytes(64, 16), 1);
    assert_eq!(optimal_lanes_for_elem_bytes(1024, 1), 64);
    assert!(!horizontal_lane_mismatch(8, rome.optimal_lanes(4)));
    assert!(horizontal_lane_mismatch(8, turin.optimal_lanes(4)));
    assert!(horizontal_lane_mismatch(8, wasm.optimal_lanes(4)));

    // 8-lane u32 horizontal ballot definition.
    let ballot8_src = r#"
pub fn probe_tag8_ballot(tags: &[u32; 8], needle: u32, out: &mut [u32; 1]) {
    let mut mask = 0u32;
    for i in 0..8 {
        if tags[i] == needle {
            mask |= 1u32 << i;
        }
    }
    out[0] = mask;
}
"#;
    let f_rome = audit_covenant_membrane(ballot8_src, &rome, 16 * 1024);
    let f_turin = audit_covenant_membrane(ballot8_src, &turin, 16 * 1024);
    let f_wasm = audit_covenant_membrane(ballot8_src, &wasm, 16 * 1024);

    assert!(f_rome.is_empty(), "zen2_rome 256b matches 8-lane u32 ballot");
    assert_eq!(f_turin.len(), 1);
    assert_eq!(f_wasm.len(), 1);
    assert_ne!(f_rome.len(), f_turin.len());
    assert_ne!(f_rome.len(), f_wasm.len());
    assert_ne!(f_turin[0].expected, f_wasm[0].expected);

    assert_eq!(f_turin[0].kind, MembraneKind::HorizontalLaneWidthMismatch);
    assert_eq!(f_turin[0].kind.code(), "MEMB-02");
    assert_eq!(f_turin[0].observed, 8);
    assert_eq!(f_turin[0].expected, 16);
    assert!(f_turin[0].recommendation.contains("zero-cc --emit-spec lz_bundle --cpu zen5_turin"));

    assert_eq!(f_wasm[0].observed, 8);
    assert_eq!(f_wasm[0].expected, 4);
    assert!(f_wasm[0].recommendation.contains("zero-cc --emit-spec lz_bundle --cpu wasm32_simd128"));

    // 32-lane u8 LCE definition.
    let lce32_src = r#"
pub fn match_eq32_len(a: &[u8; 32], b: &[u8; 32], out: &mut [u32; 1]) {
    let mut eq_mask = 0u32;
    for i in 0..32 {
        if a[i] == b[i] {
            eq_mask |= 1u32 << i;
        }
    }
    out[0] = (!eq_mask).trailing_zeros();
}
"#;
    let lce_rome = audit_covenant_membrane(lce32_src, &rome, 16 * 1024);
    let lce_turin = audit_covenant_membrane(lce32_src, &turin, 16 * 1024);
    let lce_wasm = audit_covenant_membrane(lce32_src, &wasm, 16 * 1024);
    assert!(lce_rome.is_empty());
    assert_eq!(lce_turin.len(), 1);
    assert_eq!(lce_turin[0].observed, 32);
    assert_eq!(lce_turin[0].expected, 64);
    assert_eq!(lce_wasm.len(), 1);
    assert_eq!(lce_wasm[0].observed, 32);
    assert_eq!(lce_wasm[0].expected, 16);
    assert_ne!(lce_rome.len(), lce_turin.len());
    assert_ne!(lce_turin[0].expected, lce_wasm[0].expected);

    // External call-site audit (run_probe_tag8_ballot / run_match_eq32_len not defined locally).
    let call_src = r#"
pub fn dispatch_lz(tags: &[u32; 8], a: &[u8; 32], b: &[u8; 32]) -> u32 {
    let m = run_probe_tag8_ballot(tags, 7);
    let l = run_match_eq32_len(a, b);
    m ^ l
}
"#;
    let call_rome = audit_covenant_membrane(call_src, &rome, 16 * 1024);
    let call_turin = audit_covenant_membrane(call_src, &turin, 16 * 1024);
    let call_wasm = audit_covenant_membrane(call_src, &wasm, 16 * 1024);
    assert!(call_rome.is_empty());
    assert_eq!(call_turin.len(), 2);
    assert_eq!(call_wasm.len(), 2);
    assert_ne!(call_rome.len(), call_turin.len());
    assert_eq!(call_turin[0].symbol, "run_probe_tag8_ballot");
    assert_eq!(call_turin[0].expected, 16);
    assert_eq!(call_turin[1].symbol, "run_match_eq32_len");
    assert_eq!(call_turin[1].expected, 64);
    assert_eq!(call_wasm[0].expected, 4);
    assert_eq!(call_wasm[1].expected, 16);
}

#[test]
fn law4_membrane_emit_parse_and_report_determinism() {
    let turin = profile_by_name("zen5_turin");
    let combined_src = r#"
struct DpScratch {
    head6: Box<[[u32; 8]; 8192]>,
}
pub fn probe_tag8_ballot(tags: &[u32; 8], needle: u32, out: &mut [u32; 1]) {
    let mut m = 0u32;
    for i in 0..8 {
        if tags[i] == needle {
            m |= 1u32 << i;
        }
    }
    out[0] = m;
}
"#;
    let findings = audit_covenant_membrane(combined_src, &turin, 185 * 1024);
    assert_eq!(findings.len(), 2);
    assert_eq!(findings[0].kind, MembraneKind::BucketEvictionShiftTax);
    assert_eq!(findings[1].kind, MembraneKind::HorizontalLaneWidthMismatch);

    for f in &findings {
        let emitted = emit_membrane_record(f);
        assert!(emitted.starts_with("MEMB1|"));
        assert!(emitted.is_ascii());
        let parsed = parse_membrane_record(&emitted).expect("MEMB1 parse roundtrip");
        assert_eq!(&parsed, f);
        assert_eq!(emit_membrane_record(&parsed), emitted);
    }

    assert_eq!(parse_membrane_record("BADHDR|BucketEvictionShiftTax|1|s|8|1|d|r"), None);
    assert_eq!(parse_membrane_record("MEMB1|UnknownKind|1|s|8|1|d|r"), None);
    assert_eq!(parse_membrane_record("MEMB1|BucketEvictionShiftTax|1|s|8|1|d|r|extra"), None);

    let verdict = evaluate_dead_mans_switch(2301, 2000, 2, 28, 28);
    let rep1 = format_membrane_report(&turin, 185 * 1024, verdict, &findings);
    let rep2 = format_membrane_report(&turin, 185 * 1024, verdict, &findings);
    assert_eq!(rep1, rep2);
    assert!(rep1.is_ascii());
    assert!(rep1.contains("verdict=FuseC_SiliconCalibrationDrift"));
    assert!(rep1.contains("MEMB1|BucketEvictionShiftTax|"));
    assert!(rep1.contains("MEMB1|HorizontalLaneWidthMismatch|"));
}
