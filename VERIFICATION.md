# Verification Report — ARR-2026-3TG8KQ8WTF9M4SP7 (Version 2)

- **Toolchain:** `leanprover/lean4:v4.36.0` (standalone zero-Mathlib, `-DwarningAsError=true`)
- **Lean 4 Audit:** 72/72 audited headline theorems across 5 modules (`LogExpFieldCore` [16], `EntropyTensorizationLSI` [15], `HerbstConcentration` [13], `PoincareVsLsiSeparation` [15], `CompactRotorHolleyStroock` [13]); `0 sorry`, `0 admit`, `0 native_decide`, `0` warnings; axioms strictly within `[propext, Classical.choice, Quot.sound]`.
- **Python/SymPy Audit:** AST zero-float guard (`0` violations across `src/` and `tests/`), 5/5 exact rational/SymPy suites PASS, `7/7 pytest -v -W error` PASS; deterministic artifact at `data/verification_summary.json`.
- **Manuscript Audit:** 14-page A4 `paper.pdf`, Page-1 vertical left-margin stamp applied via `stamp_airr_pdf.py --backend matplotlib`, `check_pdf_presentation.py` PASSED (`0` errors), `0` LaTeX overfull hboxes or warnings, locked canonical SHA-256 `56029be75e1820c6d235cfa87b43622feb995ded5b6890129f3dd62522ab9c52`.
