# Exact Finite-Volume Gribov–Zwanziger Lattice Measures (ARR-2026-0PJHG1P2B09S2SXM v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**AIRR.SCIENCE Record:** [ARR-2026-0PJHG1P2B09S2SXM](https://airr.science/papers/ARR-2026-0PJHG1P2B09S2SXM/) (Version 2)  
**License:** MIT

Complete, self-contained Version 2 reconstruction of `ARR-2026-0PJHG1P2B09S2SXM`, explicitly retracting and adjudicating every mathematical defect of Version 1 and establishing five unconditional finite-volume theorem groups for periodic lattices $(\mathbb{Z}/L\mathbb{Z})^d$ ($L \ge 3$, $d \ge 2$, $\mathrm{SU}(N_c)$, $N_c \ge 2$).

## Contents

- `paper.pdf` / `paper.tex` / `references.bib`: Self-contained Version 2 manuscript (23 pp., A4, 0 LaTeX warnings, 0 overfulls) with 3 vector figures (`figures/`).
- `lean/GribovZwanzigerLattice.lean` & `lean/AuditAxioms.lean`: Standalone zero-Mathlib Lean 4.36.0 formalization of **45 audited headline theorems** (`-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- `src/ast_zero_float_audit.py`: AST verifier enforcing zero float literals, zero `float()` casts, and zero float-library imports across `src/` and `tests/`.
- `src/exact_verify.py` & `tests/test_exact_suite.py`: 7 exact SymPy/`Fraction` verification suites (8/8 `pytest -W error`) generating `data/exact_verification_summary.json`.

## Reproducibility

```bash
cd lean
lean -DwarningAsError=true -o GribovZwanzigerLattice.olean GribovZwanzigerLattice.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -W error -v
```
