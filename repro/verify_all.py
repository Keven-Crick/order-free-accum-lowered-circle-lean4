#!/usr/bin/env python3
"""Offline hygiene and symbol verifier for order-free-accum-lowered-circle-lean4 v1.0.0."""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(ROOT.glob("*.lean"))
assert len(lean_files) == 30, f"Expected 30 Lean files (29 modules + Audit.lean), got {len(lean_files)}"
for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f.name}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
for sym in ["cFFTL_eq", "fftStdL_inv", "acc_exact", "lowered_acc_exact", "tree_raw", "exact_modT", "executeT", "r13_spot"]:
    assert sym in audit, f"Missing {sym} in Audit.lean"

assert (ROOT / "paper" / "main.pdf").is_file()
assert not (ROOT / ".github").exists(), "Forbidden .github directory present"
print("PASS: verified 29 pure-Init Lean modules + Audit.lean (0 sorry/axiom/native_decide/Mathlib, 0 .github) and paper/main.pdf.")
