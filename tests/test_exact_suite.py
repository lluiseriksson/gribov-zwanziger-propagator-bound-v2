"""Pytest suite for ARR-2026-0PJHG1P2B09S2SXM v2 (zero-float exact verification)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_zero_float_ast_audit() -> None:
    violations = ast_zero_float_audit.run_audit(ROOT)
    assert violations == [], f"Zero-float violations: {violations}"


def test_suite_1_popoviciu_adjoint_constants() -> None:
    res = exact_verify.suite_1_popoviciu_adjoint_constants()
    assert res["passed"] is True
    assert res["c_ad_sq_table"]["2"] == "1"
    assert res["c_ad_sq_table"]["3"] == "3/4"
    assert res["c_ad_sq_table"]["4"] == "1/2"
    assert res["c_ad_sq_table"]["5"] == "5/12"


def test_suite_2_operator_taxonomy_and_parity() -> None:
    res = exact_verify.suite_2_operator_taxonomy_and_parity()
    assert res["passed"] is True
    assert res["L4_checkerboard_W_sym_frob_sq"] == 0
    assert res["L4_checkerboard_W_link_frob_sq"] == 32
    assert res["L3_det_parity_diff"] == "0"


def test_suite_3_deterministic_horizon_bounds() -> None:
    res = exact_verify.suite_3_deterministic_horizon_bounds()
    assert res["passed"] is True
    assert res["plane_wave_A_perp_free"] is True
    assert res["d2_bound_constant_SU2"] == "72"
    assert res["d2_bound_constant_SU3"] == "36"


def test_suite_4_zwanziger_horizon_convexity_and_coercivity() -> None:
    res = exact_verify.suite_4_zwanziger_horizon_convexity_and_coercivity()
    assert res["passed"] is True
    assert res["L3_d2_weak_field_H"] == "8/9"


def test_suite_5_v1_adjudication_and_two_loop_shift() -> None:
    res = exact_verify.suite_5_v1_adjudication_and_two_loop_shift()
    assert res["passed"] is True
    assert res["L3_d2_g4_two_loop_term1"] == "11/5832"
    assert res["L3_d2_g4_two_loop_term2"] == "1/11664"
    assert res["L3_d2_g4_two_loop_total"] == "23/11664"


def test_suite_6_rgz_spectral_positivity_nogo() -> None:
    res = exact_verify.suite_6_rgz_spectral_positivity_nogo()
    assert res["passed"] is True
    assert res["os_hankel_identity_verified"] is True


def test_suite_7_d3_sign_flip_exact() -> None:
    res = exact_verify.suite_7_d3_sign_flip_exact()
    assert res["passed"] is True
    assert res["L_star_d3"] == 42
