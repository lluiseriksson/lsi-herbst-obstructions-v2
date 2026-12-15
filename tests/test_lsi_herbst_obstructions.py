"""Exact zero-float pytest suite for ARR-2026-3TG8KQ8WTF9M4SP7 Version 2."""

from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_guard() -> None:
    targets = sorted(
        list((REPO_ROOT / "src").glob("*.py")) + list((REPO_ROOT / "tests").glob("*.py"))
    )
    res = vzf.audit_zero_float_files(targets)
    assert res["status"] == "PASS"
    assert res["violations"] == 0


def test_suite1_logexp_real_model() -> None:
    res = vzf.verify_suite1_logexp_real_model()
    assert res["status"] == "PASS"
    assert res["ln2_lower"] == "82/119"
    assert res["ln2_upper"] == "101/144"


def test_suite2_entropy_tensorization() -> None:
    res = vzf.verify_suite2_entropy_tensorization()
    assert res["status"] == "PASS"
    assert res["chain_rule_residual"] == "0"
    assert res["tensorization_bregman_identity_residual"] == "0"


def test_suite3_herbst_and_bobkov_ledoux() -> None:
    res = vzf.verify_suite3_herbst_and_bobkov_ledoux()
    assert res["status"] == "PASS"
    assert res["herbst_ode_identity_residual"] == "0"
    assert res["bobkov_ledoux_identity_residual"] == "0"


def test_suite4_poincare_vs_lsi_and_bernoulli() -> None:
    res = vzf.verify_suite4_poincare_vs_lsi_and_bernoulli()
    assert res["status"] == "PASS"
    assert res["geom_uniform_poincare_floor"] == "1/5"
    assert res["bernoulli_dsc_witness_residual"] == "0"


def test_suite5_compact_rotor_and_holley_stroock() -> None:
    res = vzf.verify_suite5_compact_rotor_and_holley_stroock()
    assert res["status"] == "PASS"
    assert res["su_d4_bakry_emery_thresholds"]["SU(2)_d4"] == "1/12"
    assert res["su_d4_bakry_emery_thresholds"]["SU(3)_d4"] == "1/8"
    assert res["double_well_rayleigh_quotient"] == "exp(-B)/2"
    assert res["z2_two_spin_ising_rayleigh_quotient"] == "exp(-2*beta)"


def test_lean_audit_file_and_summary_artifact() -> None:
    assert vzf.main() == 0
    summary_file = REPO_ROOT / "data" / "verification_summary.json"
    assert summary_file.exists()
    audit_lean = REPO_ROOT / "lean" / "AuditAxioms.lean"
    assert audit_lean.exists()
    decl_lines = [
        line for line in audit_lean.read_text(encoding="utf-8").splitlines()
        if line.startswith("#print axioms LsiHerbstObstructionsV2.")
    ]
    assert len(decl_lines) == 72
