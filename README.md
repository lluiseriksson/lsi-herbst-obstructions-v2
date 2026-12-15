# Entropy Tensorization, Herbst Sub-Gaussian Concentration, and Sharp Compact-Rotor and Double-Well Obstructions to Uniform Log-Sobolev Inequalities

Canonical AIRR.SCIENCE Record: **ARR-2026-3TG8KQ8WTF9M4SP7** (Version 2)  
URL: https://airr.science/papers/ARR-2026-3TG8KQ8WTF9M4SP7/  
Author: **Lluis Eriksson**, Independent Researcher, Östersund, Sweden (`editor@airr.science`)

## Scope & Retraction Summary

Version 2 explicitly retracts all unproved four-dimensional continuum Yang–Mills, volume-uniform lattice LSI, cross-scale derivative (`H-XSD`), Dobrushin contraction (`H-DOB`), and transfer-matrix mass-gap claims from Version 1 (see Table 1 of `paper.pdf`). In their place, it delivers a self-contained, standalone zero-Mathlib Lean 4.36.0 formalization of **72 audited headline theorems** across five modules, mirrored 1:1 by an AST-audited zero-float Python/SymPy suite (`5/5` suites, `7/7 pytest -W error`).

## Lean 4.36.0 Modules (72 Audited Theorems)

- `lean/LogExpFieldCore.lean` (16 theorems): zero-axiom Hermite–Hadamard `LogExpModel`, finite Fubini, discrete Herbst secant bound, quadratic entropy floor, and exact rational `ln 2` brackets `82/119 <= log 2 <= 101/144`.
- `lean/EntropyTensorizationLSI.lean` (15 theorems): Gibbs nonnegativity, homogeneity, Donsker–Varadhan duality, 2-factor chain rule and entropy tensorization, exact product LSI optimality `min(alpha_1, alpha_2)`, inductive N-fold volume-independent preservation, and zero-calculus finite-space `LSI => Poincare`.
- `lean/HerbstConcentration.lean` (13 theorems): algebraic Herbst identity, zero-calculus edge-Lipschitz exponential energy bound, discrete (`exp(-alpha r^2 / L^2)`) and continuum (`exp(-alpha r^2 / (2 L^2))`) Chernoff tails, and Bobkov–Ledoux 1-step & m-step Poincare MGF recurrence.
- `lean/PoincareVsLsiSeparation.lean` (15 theorems): weighted Cauchy–Schwarz, geometric birth–death chain uniform Poincare gap `(1-r)^2/(1+r^2)` (`>= 1/5` over core `Rat`), exact exponential tail, refutation of uniform sub-Gaussian concentration, `O(1/N)` LSI collapse, and exact rational attainment & sharp brackets for asymmetric Bernoulli `alpha_DSC(p)` vs Poincare gap `1`.
- `lean/CompactRotorHolleyStroock.lean` (13 theorems): periodic Wilson rotor concavity, 4/6-clock `Rat` second differences, `SU(Nc)` Bakry–Emery breakdown threshold `beta > Nc/(4k)`, linear volume oscillation, variational Holley–Stroock `exp(-osc V)` and `exp(-2 osc V)` bounds, naive volume-wide collapse, and exact exponential sharpness witnesses on the 3-state double well (`<= exp(-B)/2`) and 4-state ferromagnetic `Z2` two-spin Ising model (`<= exp(-2 beta)`).
- `lean/AuditAxioms.lean`: prints axioms for all 72 headline theorems (strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 admit`, `0 native_decide`).

## Reproducibility

```bash
lake build
lake env lean lean/AuditAxioms.lean
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
