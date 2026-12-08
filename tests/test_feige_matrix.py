"""Pytest test suite with strict zero-float AST audit for Cycle #71."""

from __future__ import annotations

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf


def test_zero_float_ast_audit() -> None:
    """Enforce zero float literals, zero float() calls, and zero '/' (ast.Div) in verify_zero_float.py."""
    src_path = ROOT / "scripts" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    float_nodes = []
    float_calls = []
    div_nodes = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_nodes.append((node.lineno, node.value))
        if isinstance(node, ast.Call):
            fn = node.func
            if (isinstance(fn, ast.Name) and fn.id == "float") or (
                isinstance(fn, ast.Attribute) and fn.attr == "float"
            ):
                float_calls.append(node.lineno)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_nodes.append(node.lineno)
    assert not float_nodes, f"Float literals found: {float_nodes}"
    assert not float_calls, f"float() calls found at lines: {float_calls}"
    assert not div_nodes, f"ast.Div ('/') operators found at lines: {div_nodes}"


def test_theorem1_block_frobenius() -> None:
    res = vzf.verify_theorem1_block_frobenius()
    assert res["n2_probability_reduction_exact"] is True
    assert res["rank1_characteristic_exact"] is True


def test_theorem2_exact_two_matrix_dft() -> None:
    res = vzf.verify_theorem2_exact_two_matrix_dft()
    assert res["inhomogeneous_exact_d2_d3"] is True
    assert res["sic_povm_d2_strictly_beaten_by_dft"] is True


def test_theorem3_vectorial_abel_helly() -> None:
    res = vzf.verify_theorem3_vectorial_abel_helly()
    assert res["all_d_halfspace_identity_exact"] is True
    assert res["helly_abel_identity_exact"] is True
    assert res["symmetric_extremizer_lam3"] is True
    assert res["asymmetric_iid_extremizer_lam3"] is True


def test_theorem4_caratheodory_clifford_mub() -> None:
    res = vzf.verify_theorem4_caratheodory_clifford_mub()
    assert res["clifford_d2_pauli_exact"] is True
    assert res["clifford_d4_cl5_exact_all_32_signs"] is True
    assert res["mub_c3_det_counts"] == {"0": 9, "9": 18}
    assert res["mub_c3_exact_min_lmax"] == 6


def test_theorem5_scalar_feige_collapse() -> None:
    res = vzf.verify_theorem5_scalar_feige_collapse()
    assert res["scalar_feige_collapse_all_d_ge_2"] is True
