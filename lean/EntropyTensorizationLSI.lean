import LogExpFieldCore

/-!
# EntropyTensorizationLSI

Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 1 for `ARR-2026-3TG8KQ8WTF9M4SP7` (v2):
- Finite probability spaces, relative entropy `Ent_μ(f)` (extending continuously via `0 log 0 = 0`),
  KL divergence, Gibbs nonnegativity, exact homogeneity, Donsker–Varadhan variational principle,
  and shift-variational upper bound `Ent_μ(f) ≤ E_μ[f log(f/c) - f + c]`.
- Exact 2-factor entropy chain rule, marginal subadditivity via variational duality, and exact
  entropy tensorization `Ent_{μ₁ ⊗ μ₂}(f) ≤ E₁[Ent₂(f)] + E₂[Ent₁(f)]`.
- Exact preservation of the optimal LSI constant `α_LSI(μ₁ ⊗ μ₂) = min(α₁, α₂)` (both lower bound
  via tensorization and sharp upper bound via cylinder observables), plus inductive N-fold
  volume-independent product LSI preservation.
- General finite-space `LSI ⇒ Poincaré` (`α · Var_μ(g) ≤ E(g)`) proved without calculus via
  `phi_lower_bound` and the Archimedean property.
-/

namespace LsiHerbstObstructionsV2

open Classical

section FiniteEntropy

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- A finite strictly positive probability measure on `{0, …, n-1}`. -/
structure ProbMeasure (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (n : Nat) where
  w : Nat → R
  pos : ∀ i, i < n → 0 < w i
  sum_one : fsum w n = 1

/-- Expectation `E_μ[f] = ∑_{i < n} μ(i) f(i)`. -/
def expect {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) : R :=
  fsum (fun i => μ.w i * f i) n

/-- Variance `Var_μ(f) = E_μ[(f - E_μ[f])^2]`. -/
def variance {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) : R :=
  expect μ (fun i => (f i - expect μ f) * (f i - expect μ f))

theorem expect_const {n : Nat} (μ : ProbMeasure R n) (c : R) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [fsum_mul_right, μ.sum_one]
  grind

theorem expect_add {n : Nat} (μ : ProbMeasure R n) (f g : Nat → R) :
    expect μ (fun i => f i + g i) = expect μ f + expect μ g := by
  unfold expect
  rw [← fsum_add]
  exact fsum_congr (fun i _ => by grind)

theorem expect_sub {n : Nat} (μ : ProbMeasure R n) (f g : Nat → R) :
    expect μ (fun i => f i - g i) = expect μ f - expect μ g := by
  unfold expect
  rw [← fsum_sub]
  exact fsum_congr (fun i _ => by grind)

theorem expect_mul_left {n : Nat} (μ : ProbMeasure R n) (c : R) (f : Nat → R) :
    expect μ (fun i => c * f i) = c * expect μ f := by
  unfold expect
  rw [← fsum_mul_left]
  exact fsum_congr (fun i _ => by grind)

theorem expect_nonneg {n : Nat} (μ : ProbMeasure R n) {f : Nat → R}
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ expect μ f :=
  fsum_nonneg (fun i hi => mul_nonneg_of (by have := μ.pos i hi; grind) (hf i hi))

theorem expect_pos {n : Nat} (μ : ProbMeasure R n) (hn : 0 < n) {f : Nat → R}
    (hf : ∀ i, i < n → 0 < f i) : 0 < expect μ f :=
  fsum_pos_of_exists (j := 0)
    (fun i hi => mul_nonneg_of (by have := μ.pos i hi; grind) (by have := hf i hi; grind))
    hn (mul_pos_of (μ.pos 0 hn) (hf 0 hn))

theorem expect_mono {n : Nat} (μ : ProbMeasure R n) {f g : Nat → R}
    (h : ∀ i, i < n → f i ≤ g i) : expect μ f ≤ expect μ g :=
  fsum_mono (fun i hi => mul_le_mul_left_of (h i hi) (by have := μ.pos i hi; grind))

theorem expect_congr {n : Nat} (μ : ProbMeasure R n) {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : expect μ f = expect μ g :=
  fsum_congr (fun i hi => by rw [h i hi])

theorem variance_eq_expect_sq_sub {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) :
    variance μ f = expect μ (fun i => f i * f i) - expect μ f * expect μ f := by
  unfold variance
  let m := expect μ f
  have h1 : expect μ (fun i => (f i - m) * (f i - m)) =
      expect μ (fun i => f i * f i - 2 * m * f i + m * m) :=
    expect_congr μ (fun i _ => by grind)
  rw [h1, expect_add, expect_sub, expect_const, expect_mul_left]
  grind

theorem variance_le_expect_sq {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) :
    variance μ f ≤ expect μ (fun i => f i * f i) := by
  rw [variance_eq_expect_sq_sub]
  have hsq := sq_nonneg_of (expect μ f)
  grind

theorem variance_shift {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) (c : R) :
    variance μ (fun i => f i + c) = variance μ f := by
  unfold variance
  have hm : expect μ (fun i => f i + c) = expect μ f + c := by
    rw [expect_add, expect_const]
  rw [hm]
  exact expect_congr μ (fun i _ => by grind)

theorem variance_scale {n : Nat} (μ : ProbMeasure R n) (c : R) (f : Nat → R) :
    variance μ (fun i => c * f i) = c * c * variance μ f := by
  unfold variance
  rw [expect_mul_left]
  rw [← expect_mul_left μ (c * c)]
  exact expect_congr μ (fun i _ => by grind)

/-- Continuous extension of `x ↦ x log x` with `0 log 0 = 0`. -/
noncomputable def entTerm (L : LogExpModel R) (x : R) : R :=
  if 0 < x then x * L.log x else 0

theorem entTerm_pos (L : LogExpModel R) {x : R} (hx : 0 < x) :
    entTerm L x = x * L.log x := by
  unfold entTerm; simp [hx]

theorem entTerm_zero (L : LogExpModel R) : entTerm L 0 = 0 := by
  unfold entTerm
  have h : ¬ (0 : R) < 0 := by grind
  simp [h]

theorem entTerm_mul (L : LogExpModel R) {c x : R} (hc : 0 < c) (hx : 0 ≤ x) :
    entTerm L (c * x) = c * entTerm L x + c * x * L.log c := by
  by_cases hxp : 0 < x
  · have hcx : 0 < c * x := mul_pos_of hc hxp
    rw [entTerm_pos L hcx, entTerm_pos L hxp, L.log_mul hc hxp]
    grind
  · have hx0 : x = 0 := by grind
    subst hx0
    have hcx0 : c * 0 = 0 := by grind
    rw [hcx0, entTerm_zero L]
    grind

/-- Pointwise Bregman / KL generator `φ_c(x) = x log(x/c) - x + c ≥ 0` for `x ≥ 0, c > 0`. -/
theorem entTerm_bregman_nonneg (L : LogExpModel R) {x c : R} (hx : 0 ≤ x) (hc : 0 < c) :
    0 ≤ entTerm L x - x * L.log c - x + c := by
  by_cases hxp : 0 < x
  · rw [entTerm_pos L hxp]
    have hcx : 0 < c / x := div_pos_of hc hxp
    have hlog := log_le_sub_one L hcx
    rw [log_div L hc hxp] at hlog
    have hmul := mul_le_mul_left_of hlog (by grind : 0 ≤ x)
    have hxc : x * (c / x - 1) = c - x := by
      have hxne : x ≠ 0 := by grind
      grind
    grind
  · have hx0 : x = 0 := by grind
    subst hx0
    rw [entTerm_zero L]
    grind

/-- KL divergence `KL(ν ‖ μ) = ∑_{i < n} ν(i) log(ν(i) / μ(i))`. -/
def klDiv (L : LogExpModel R) {n : Nat} (ν μ : ProbMeasure R n) : R :=
  fsum (fun i => ν.w i * L.log (ν.w i / μ.w i)) n

/-- Relative entropy `Ent_μ(f) = E_μ[entTerm(f)] - E_μ[f] log(E_μ[f])`. -/
noncomputable def entropy (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) : R :=
  expect μ (fun i => entTerm L (f i)) - expect μ f * L.log (expect μ f)

/-- Headline 17: Gibbs inequality `KL(ν ‖ μ) ≥ 0`. -/
theorem klDiv_nonneg (L : LogExpModel R) {n : Nat} (ν μ : ProbMeasure R n) :
    0 ≤ klDiv L ν μ := by
  unfold klDiv
  have hterm : ∀ i, i < n → ν.w i - μ.w i ≤ ν.w i * L.log (ν.w i / μ.w i) := by
    intro i hi
    have hν := ν.pos i hi
    have hμ := μ.pos i hi
    have hlog := log_le_sub_one L (div_pos_of hμ hν)
    rw [log_div L hμ hν] at hlog
    rw [log_div L hν hμ]
    have hmul := mul_le_mul_left_of hlog (by grind : 0 ≤ ν.w i)
    have hid : ν.w i * (μ.w i / ν.w i - 1) = μ.w i - ν.w i := by
      have hne : ν.w i ≠ 0 := by grind
      grind
    grind
  have hsum := fsum_mono hterm
  rw [fsum_sub, ν.sum_one, μ.sum_one] at hsum
  grind

/-- Headline 18: Exact positive homogeneity `Ent_μ(c f) = c Ent_μ(f)` for `c > 0`, `f ≥ 0`, `E_μ[f] > 0`. -/
theorem entropy_homog (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n)
    {c : R} (hc : 0 < c) {f : Nat → R}
    (hf : ∀ i, i < n → 0 ≤ f i) (hEf : 0 < expect μ f) :
    entropy L μ (fun i => c * f i) = c * entropy L μ f := by
  unfold entropy
  rw [expect_mul_left μ c f, L.log_mul hc hEf]
  have h1 : expect μ (fun i => entTerm L (c * f i)) =
      c * expect μ (fun i => entTerm L (f i)) + c * expect μ f * L.log c := by
    have hcongr : expect μ (fun i => entTerm L (c * f i)) =
        expect μ (fun i => c * entTerm L (f i) + (c * L.log c) * f i) :=
      expect_congr μ (fun i hi => by
        rw [entTerm_mul L hc (hf i hi)]
        grind)
    rw [hcongr, expect_add, expect_mul_left, expect_mul_left]
    grind
  rw [h1]
  grind

/-- Headline 19: Shift-variational upper bound `Ent_μ(f) ≤ E_μ[entTerm(f) - f log c - f + c]`
for every `c > 0` and `f ≥ 0` with `E_μ[f] > 0` (exact foundation of Holley–Stroock). -/
theorem entropy_shift_variational (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n)
    {f : Nat → R} (hEf : 0 < expect μ f) {c : R} (hc : 0 < c) :
    entropy L μ f ≤ expect μ (fun i => entTerm L (f i) - f i * L.log c - f i + c) := by
  unfold entropy
  have hlin : expect μ (fun i => entTerm L (f i) - f i * L.log c - f i + c) =
      expect μ (fun i => entTerm L (f i)) - expect μ f * L.log c - expect μ f + c := by
    have h0 : expect μ (fun i => entTerm L (f i) - f i * L.log c - f i + c) =
        expect μ (fun i => (entTerm L (f i) - (L.log c) * f i - f i) + c) :=
      expect_congr μ (fun i _ => by grind)
    rw [h0, expect_add, expect_sub, expect_sub, expect_mul_left, expect_const]
    grind
  rw [hlin]
  have hlog := log_le_sub_one L (div_pos_of hc hEf)
  rw [log_div L hc hEf] at hlog
  have hmul := mul_le_mul_left_of hlog (by grind : 0 ≤ expect μ f)
  have hid : expect μ f * (c / expect μ f - 1) = c - expect μ f := by
    have hne : expect μ f ≠ 0 := by grind
    grind
  grind

/-- Headline 20: Nonnegativity of relative entropy `Ent_μ(f) ≥ 0` for `f ≥ 0`, `E_μ[f] > 0`. -/
theorem entropy_nonneg (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n)
    {f : Nat → R} (hf : ∀ i, i < n → 0 ≤ f i) (hEf : 0 < expect μ f) :
    0 ≤ entropy L μ f := by
  have h1 : entropy L μ f =
      expect μ (fun i => entTerm L (f i) - f i * L.log (expect μ f) - f i + expect μ f) := by
    unfold entropy
    have h0 : expect μ (fun i => entTerm L (f i) - f i * L.log (expect μ f) - f i + expect μ f) =
        expect μ (fun i => (entTerm L (f i) - (L.log (expect μ f)) * f i - f i) + expect μ f) :=
      expect_congr μ (fun i _ => by grind)
    rw [h0, expect_add, expect_sub, expect_sub, expect_mul_left, expect_const]
    grind
  rw [h1]
  exact expect_nonneg μ (fun i hi => entTerm_bregman_nonneg L (hf i hi) hEf)

/-- Headline 21: Donsker–Varadhan variational lower bound:
for every `f ≥ 0` with `E_μ[f] > 0` and every `g > 0` with `E_μ[g] = 1`,
`E_μ[f log g] ≤ Ent_μ(f)`. -/
theorem entropy_variational_lower (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n)
    {f g : Nat → R} (hf : ∀ i, i < n → 0 ≤ f i) (hEf : 0 < expect μ f)
    (hg_pos : ∀ i, i < n → 0 < g i) (hg_one : expect μ g = 1) :
    expect μ (fun i => f i * L.log (g i)) ≤ entropy L μ f := by
  let Z := expect μ f
  have hdiff : entropy L μ f - expect μ (fun i => f i * L.log (g i)) =
      expect μ (fun i => entTerm L (f i) - f i * L.log (Z * g i) - f i + Z * g i) := by
    unfold entropy
    have hcongr : expect μ (fun i => entTerm L (f i) - f i * L.log (Z * g i) - f i + Z * g i) =
        expect μ (fun i => ((entTerm L (f i) - f i * L.log (g i)) - (L.log Z) * f i - f i) + Z * g i) :=
      expect_congr μ (fun i hi => by
        rw [L.log_mul hEf (hg_pos i hi)]
        grind)
    rw [hcongr, expect_add, expect_sub, expect_sub, expect_sub, expect_mul_left, expect_mul_left,
        hg_one]
    grind
  have hnn : 0 ≤ expect μ (fun i => entTerm L (f i) - f i * L.log (Z * g i) - f i + Z * g i) :=
    expect_nonneg μ (fun i hi => entTerm_bregman_nonneg L (hf i hi) (mul_pos_of hEf (hg_pos i hi)))
  grind

/-- Headline 22: Exact attainment of the Donsker–Varadhan supremum at `g = f / E_μ[f]`. -/
theorem entropy_variational_attained (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n)
    {f : Nat → R} (hf : ∀ i, i < n → 0 < f i) (hEf : 0 < expect μ f) :
    expect μ (fun i => f i * L.log (f i / expect μ f)) = entropy L μ f := by
  unfold entropy
  have h1 : expect μ (fun i => f i * L.log (f i / expect μ f)) =
      expect μ (fun i => entTerm L (f i) - (L.log (expect μ f)) * f i) :=
    expect_congr μ (fun i hi => by
      rw [log_div L (hf i hi) hEf, entTerm_pos L (hf i hi)]
      grind)
  rw [h1, expect_sub, expect_mul_left]
  grind

end FiniteEntropy

section ProductTensorization

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Product-space expectation `E_{μ₁ ⊗ μ₂}[f] = ∑_i μ₁(i) ∑_j μ₂(j) f(i, j)`. -/
def prodExpect {m n : Nat} (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n)
    (f : Nat → Nat → R) : R :=
  expect μ₁ (fun i => expect μ₂ (fun j => f i j))

/-- Product-space relative entropy `Ent_{μ₁ ⊗ μ₂}(f)`. -/
noncomputable def prodEntropy (L : LogExpModel R) {m n : Nat}
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) (f : Nat → Nat → R) : R :=
  prodExpect μ₁ μ₂ (fun i j => entTerm L (f i j)) -
    prodExpect μ₁ μ₂ f * L.log (prodExpect μ₁ μ₂ f)

theorem prodExpect_swap {m n : Nat} (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n)
    (f : Nat → Nat → R) :
    prodExpect μ₁ μ₂ f = expect μ₂ (fun j => expect μ₁ (fun i => f i j)) := by
  unfold prodExpect expect
  have h1 : fsum (fun i => μ₁.w i * fsum (fun j => μ₂.w j * f i j) n) m =
      fsum (fun i => fsum (fun j => μ₁.w i * (μ₂.w j * f i j)) n) m :=
    fsum_congr (fun i _ => (fsum_mul_left (μ₁.w i) _ n).symm)
  rw [h1, fsum_swap]
  exact fsum_congr (fun j _ => by
    rw [← fsum_mul_left]
    exact fsum_congr (fun i _ => by grind))

/-- Headline 23: Exact 2-factor entropy chain rule on finite product spaces:
`Ent_{μ₁ ⊗ μ₂}(f) = E_{μ₁}[Ent_{μ₂}(f(i, ·))] + Ent_{μ₁}(E_{μ₂}[f(·, j)])`. -/
theorem entropy_chain_rule_two (L : LogExpModel R) {m n : Nat}
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) (f : Nat → Nat → R)
    (hF1 : ∀ i, i < m → 0 < expect μ₂ (fun j => f i j)) :
    prodEntropy L μ₁ μ₂ f =
      expect μ₁ (fun i => entropy L μ₂ (fun j => f i j)) +
      entropy L μ₁ (fun i => expect μ₂ (fun j => f i j)) := by
  unfold prodEntropy entropy prodExpect
  rw [expect_sub]
  have hcongr : expect μ₁ (fun i => entTerm L (expect μ₂ (fun j => f i j))) =
      expect μ₁ (fun i => expect μ₂ (fun j => f i j) * L.log (expect μ₂ (fun j => f i j))) :=
    expect_congr μ₁ (fun i hi => entTerm_pos L (hF1 i hi))
  rw [hcongr]
  grind

/-- Headline 24: Marginal subadditivity via Donsker–Varadhan duality (5-line proof):
`Ent_{μ₁}(E_{μ₂}[f]) ≤ E_{μ₂}[Ent_{μ₁}(f(·, j))]`. -/
theorem entropy_marginal_subadditive (L : LogExpModel R) {m n : Nat}
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) (f : Nat → Nat → R)
    (hf : ∀ i, i < m → ∀ j, j < n → 0 < f i j)
    (hF1 : ∀ i, i < m → 0 < expect μ₂ (fun j => f i j))
    (hF2 : ∀ j, j < n → 0 < expect μ₁ (fun i => f i j))
    (hZ : 0 < prodExpect μ₁ μ₂ f) :
    entropy L μ₁ (fun i => expect μ₂ (fun j => f i j)) ≤
      expect μ₂ (fun j => entropy L μ₁ (fun i => f i j)) := by
  let F₁ : Nat → R := fun i => expect μ₂ (fun j => f i j)
  let Z : R := prodExpect μ₁ μ₂ f
  let g : Nat → R := fun i => F₁ i / Z
  have hg_pos : ∀ i, i < m → 0 < g i := fun i hi => div_pos_of (hF1 i hi) hZ
  have hg_one : expect μ₁ g = 1 := by
    have h1 : expect μ₁ g = expect μ₁ F₁ / Z := by
      unfold expect
      have h2 : fsum (fun i => μ₁.w i * (F₁ i / Z)) m =
          fsum (fun i => (μ₁.w i * F₁ i) * Z⁻¹) m :=
        fsum_congr (fun i _ => by grind)
      rw [h2, fsum_mul_right]
      grind
    rw [h1]
    have hZeq : expect μ₁ F₁ = Z := rfl
    rw [hZeq]
    have hZne : Z ≠ 0 := by grind
    grind
  have hpoint : ∀ j, j < n → expect μ₁ (fun i => f i j * L.log (g i)) ≤
      entropy L μ₁ (fun i => f i j) := by
    intro j hj
    exact entropy_variational_lower L μ₁
      (fun i hi => by have := hf i hi j hj; grind)
      (hF2 j hj) hg_pos hg_one
  have havg := expect_mono μ₂ hpoint
  have hswap : expect μ₂ (fun j => expect μ₁ (fun i => f i j * L.log (g i))) =
      expect μ₁ (fun i => F₁ i * L.log (g i)) := by
    rw [← prodExpect_swap]
    unfold prodExpect
    exact expect_congr μ₁ (fun i _ => by
      have hmul : expect μ₂ (fun j => f i j * L.log (g i)) =
          expect μ₂ (fun j => L.log (g i) * f i j) :=
        expect_congr μ₂ (fun j _ => by grind)
      rw [hmul, expect_mul_left]
      grind)
  rw [hswap] at havg
  have hatt : expect μ₁ (fun i => F₁ i * L.log (g i)) = entropy L μ₁ F₁ :=
    entropy_variational_attained L μ₁ hF1 hZ
  rw [hatt] at havg
  exact havg

/-- Headline 25: Exact 2-factor entropy tensorization on finite product spaces:
`Ent_{μ₁ ⊗ μ₂}(f) ≤ E_{μ₁}[Ent_{μ₂}(f(i, ·))] + E_{μ₂}[Ent_{μ₁}(f(·, j))]`. -/
theorem entropy_tensorization_two (L : LogExpModel R) {m n : Nat}
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) (f : Nat → Nat → R)
    (hf : ∀ i, i < m → ∀ j, j < n → 0 < f i j)
    (hF1 : ∀ i, i < m → 0 < expect μ₂ (fun j => f i j))
    (hF2 : ∀ j, j < n → 0 < expect μ₁ (fun i => f i j))
    (hZ : 0 < prodExpect μ₁ μ₂ f) :
    prodEntropy L μ₁ μ₂ f ≤
      expect μ₁ (fun i => entropy L μ₂ (fun j => f i j)) +
      expect μ₂ (fun j => entropy L μ₁ (fun i => f i j)) := by
  rw [entropy_chain_rule_two L μ₁ μ₂ f hF1]
  have hsub := entropy_marginal_subadditive L μ₁ μ₂ f hf hF1 hF2 hZ
  grind

/-- Abstract finite Dirichlet form (nonnegative quadratic functional vanishing on constants). -/
structure DirichletSpace (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (n : Nat) where
  μ : ProbMeasure R n
  E : (Nat → R) → R
  E_nonneg : ∀ h, 0 ≤ E h
  E_const_zero : ∀ c, E (fun _ => c) = 0

/-- Log-Sobolev inequality with constant `α > 0`:
`Ent_μ(h^2) ≤ (2 / α) E(h)` for all strictly positive `h`. -/
def SatisfiesLSI (L : LogExpModel R) {n : Nat} (D : DirichletSpace R n) (α : R) : Prop :=
  0 < α ∧ ∀ h : Nat → R, (∀ i, i < n → 0 < h i) →
    entropy L D.μ (fun i => h i * h i) ≤ (2 / α) * D.E h

/-- Product Dirichlet form `E_{1 ⊗ 2}(h) = E_{μ₁}[E₂(h(i, ·))] + E_{μ₂}[E₁(h(·, j))]`. -/
def prodDirichlet {m n : Nat} (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    (h : Nat → Nat → R) : R :=
  expect D₁.μ (fun i => D₂.E (fun j => h i j)) +
  expect D₂.μ (fun j => D₁.E (fun i => h i j))

/-- Headline 26: Product-space LSI lower bound:
if `D₁` satisfies LSI(`α₁`) and `D₂` satisfies LSI(`α₂`), then `D₁ ⊗ D₂` satisfies LSI(`α`)
for every `0 < α ≤ min(α₁, α₂)`. -/
theorem product_lsi_lower (L : LogExpModel R) {m n : Nat}
    (hm : 0 < m) (hn : 0 < n)
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    {α₁ α₂ α : R} (h1 : SatisfiesLSI L D₁ α₁) (h2 : SatisfiesLSI L D₂ α₂)
    (hα : 0 < α) (hα1 : α ≤ α₁) (hα2 : α ≤ α₂)
    (h : Nat → Nat → R) (hh : ∀ i, i < m → ∀ j, j < n → 0 < h i j) :
    prodEntropy L D₁.μ D₂.μ (fun i j => h i j * h i j) ≤
      (2 / α) * prodDirichlet D₁ D₂ h := by
  have hsq : ∀ i, i < m → ∀ j, j < n → 0 < h i j * h i j :=
    fun i hi j hj => mul_pos_of (hh i hi j hj) (hh i hi j hj)
  have hF1 : ∀ i, i < m → 0 < expect D₂.μ (fun j => h i j * h i j) :=
    fun i hi => expect_pos D₂.μ hn (fun j hj => hsq i hi j hj)
  have hF2 : ∀ j, j < n → 0 < expect D₁.μ (fun i => h i j * h i j) :=
    fun j hj => expect_pos D₁.μ hm (fun i hi => hsq i hi j hj)
  have hZ : 0 < prodExpect D₁.μ D₂.μ (fun i j => h i j * h i j) :=
    expect_pos D₁.μ hm hF1
  have htens := entropy_tensorization_two L D₁.μ D₂.μ (fun i j => h i j * h i j) hsq hF1 hF2 hZ
  have hb1 : expect D₁.μ (fun i => entropy L D₂.μ (fun j => h i j * h i j)) ≤
      (2 / α₂) * expect D₁.μ (fun i => D₂.E (fun j => h i j)) := by
    rw [← expect_mul_left]
    exact expect_mono D₁.μ (fun i hi => h2.2 (fun j => h i j) (fun j hj => hh i hi j hj))
  have hb2 : expect D₂.μ (fun j => entropy L D₁.μ (fun i => h i j * h i j)) ≤
      (2 / α₁) * expect D₂.μ (fun j => D₁.E (fun i => h i j)) := by
    rw [← expect_mul_left]
    exact expect_mono D₂.μ (fun j hj => h1.2 (fun i => h i j) (fun i hi => hh i hi j hj))
  have hc1 : 2 / α₂ ≤ 2 / α := div_le_div_left_of (by grind) hα hα2
  have hc2 : 2 / α₁ ≤ 2 / α := div_le_div_left_of (by grind) hα hα1
  have hnn1 : 0 ≤ expect D₁.μ (fun i => D₂.E (fun j => h i j)) :=
    expect_nonneg D₁.μ (fun i _ => D₂.E_nonneg _)
  have hnn2 : 0 ≤ expect D₂.μ (fun j => D₁.E (fun i => h i j)) :=
    expect_nonneg D₂.μ (fun j _ => D₁.E_nonneg _)
  have hs1 := mul_le_mul_right_of hc1 hnn1
  have hs2 := mul_le_mul_right_of hc2 hnn2
  unfold prodDirichlet
  grind

/-- Headline 27: Sharpness of product LSI via left cylinder observables `h(i, j) = u(i)`:
any LSI constant `α` valid for `D₁ ⊗ D₂` is valid for `D₁`. -/
theorem product_lsi_upper_left (L : LogExpModel R) {m n : Nat}
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    {α : R} (hα : 0 < α)
    (hprod : ∀ h : Nat → Nat → R, (∀ i, i < m → ∀ j, j < n → 0 < h i j) →
      prodEntropy L D₁.μ D₂.μ (fun i j => h i j * h i j) ≤ (2 / α) * prodDirichlet D₁ D₂ h) :
    SatisfiesLSI L D₁ α := by
  refine ⟨hα, fun u hu => ?_⟩
  have hcyl := hprod (fun i _ => u i) (fun i hi _ _ => hu i hi)
  have hEnt : prodEntropy L D₁.μ D₂.μ (fun i _ => u i * u i) =
      entropy L D₁.μ (fun i => u i * u i) := by
    unfold prodEntropy prodExpect entropy
    have h1 : expect D₁.μ (fun i => expect D₂.μ (fun _ => entTerm L (u i * u i))) =
        expect D₁.μ (fun i => entTerm L (u i * u i)) :=
      expect_congr D₁.μ (fun i _ => expect_const D₂.μ _)
    have h2 : expect D₁.μ (fun i => expect D₂.μ (fun _ => u i * u i)) =
        expect D₁.μ (fun i => u i * u i) :=
      expect_congr D₁.μ (fun i _ => expect_const D₂.μ _)
    rw [h1, h2]
  have hDir : prodDirichlet D₁ D₂ (fun i _ => u i) = D₁.E u := by
    unfold prodDirichlet
    have h1 : expect D₁.μ (fun i => D₂.E (fun _ => u i)) = 0 := by
      have : expect D₁.μ (fun i => D₂.E (fun _ => u i)) = expect D₁.μ (fun _ => 0) :=
        expect_congr D₁.μ (fun i _ => D₂.E_const_zero (u i))
      rw [this, expect_const]
    have h2 : expect D₂.μ (fun _ => D₁.E u) = D₁.E u := expect_const D₂.μ _
    rw [h1, h2]; grind
  rw [hEnt, hDir] at hcyl
  exact hcyl

/-- Headline 28: Sharpness of product LSI via right cylinder observables `h(i, j) = v(j)`:
any LSI constant `α` valid for `D₁ ⊗ D₂` is valid for `D₂`. -/
theorem product_lsi_upper_right (L : LogExpModel R) {m n : Nat}
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    {α : R} (hα : 0 < α)
    (hprod : ∀ h : Nat → Nat → R, (∀ i, i < m → ∀ j, j < n → 0 < h i j) →
      prodEntropy L D₁.μ D₂.μ (fun i j => h i j * h i j) ≤ (2 / α) * prodDirichlet D₁ D₂ h) :
    SatisfiesLSI L D₂ α := by
  refine ⟨hα, fun v hv => ?_⟩
  have hcyl := hprod (fun _ j => v j) (fun _ _ j hj => hv j hj)
  have hEnt : prodEntropy L D₁.μ D₂.μ (fun _ j => v j * v j) =
      entropy L D₂.μ (fun j => v j * v j) := by
    unfold prodEntropy prodExpect entropy
    rw [expect_const D₁.μ _, expect_const D₁.μ _]
  have hDir : prodDirichlet D₁ D₂ (fun _ j => v j) = D₂.E v := by
    unfold prodDirichlet
    have h1 : expect D₁.μ (fun _ => D₂.E v) = D₂.E v := expect_const D₁.μ _
    have h2 : expect D₂.μ (fun j => D₁.E (fun _ => v j)) = 0 := by
      have : expect D₂.μ (fun j => D₁.E (fun _ => v j)) = expect D₂.μ (fun _ => 0) :=
        expect_congr D₂.μ (fun j _ => D₁.E_const_zero (v j))
      rw [this, expect_const]
    rw [h1, h2]; grind
  rw [hEnt, hDir] at hcyl
  exact hcyl

/-- Headline 29: Exact product LSI characterization:
`α > 0` is a valid LSI constant for `D₁ ⊗ D₂` if and only if `α` is valid for both `D₁` and `D₂`
(equivalently `α_LSI(D₁ ⊗ D₂) = min(α_LSI(D₁), α_LSI(D₂))`). -/
theorem product_lsi_exact_iff (L : LogExpModel R) {m n : Nat}
    (hm : 0 < m) (hn : 0 < n)
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    {α : R} (hα : 0 < α) :
    (∀ h : Nat → Nat → R, (∀ i, i < m → ∀ j, j < n → 0 < h i j) →
      prodEntropy L D₁.μ D₂.μ (fun i j => h i j * h i j) ≤ (2 / α) * prodDirichlet D₁ D₂ h) ↔
    (SatisfiesLSI L D₁ α ∧ SatisfiesLSI L D₂ α) := by
  constructor
  · intro hprod
    exact ⟨product_lsi_upper_left L D₁ D₂ hα hprod, product_lsi_upper_right L D₁ D₂ hα hprod⟩
  · intro ⟨h1, h2⟩ h hh
    exact product_lsi_lower L hm hn D₁ D₂ h1 h2 hα (by grind) (by grind) h hh

/-- Flattened finite product measure `μ₁ ⊗ μ₂` on `{0, …, m*n - 1}` via `(i, j) ↦ i * n + j`. -/
def flatProdMeasure {m n : Nat} (hn : 0 < n)
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) : ProbMeasure R (m * n) where
  w := fun k => μ₁.w (k / n) * μ₂.w (k % n)
  pos := fun k hk => by
    have hq : k / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hk
    have hr : k % n < n := Nat.mod_lt k hn
    exact mul_pos_of (μ₁.pos _ hq) (μ₂.pos _ hr)
  sum_one := by
    have hsplit : ∀ a : Nat,
        fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n)) (a * n) =
        fsum (fun i => μ₁.w i * fsum μ₂.w n) a := by
      intro a
      induction a with
      | zero => simp only [Nat.zero_mul, fsum]
      | succ q ih =>
        have hstep : ∀ r : Nat, r ≤ n →
            fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n)) (q * n + r) =
            fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n)) (q * n) +
            μ₁.w q * fsum μ₂.w r := by
          intro r hr
          induction r with
          | zero => simp only [Nat.add_zero, fsum]; grind
          | succ r' ihr =>
            have hr' : r' < n := Nat.lt_of_succ_le hr
            have hdiv : (q * n + r') / n = q := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr', Nat.zero_add]
            have hmod : (q * n + r') % n = r' := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
            rw [Nat.add_succ]
            simp only [fsum]
            rw [ihr (Nat.le_of_lt hr'), hdiv, hmod]
            grind
        have hmul : (q + 1) * n = q * n + n := Nat.succ_mul q n
        rw [hmul, hstep n (Nat.le_refl n), ih]
        simp only [fsum]
    rw [hsplit m]
    have hcongr : fsum (fun i => μ₁.w i * fsum μ₂.w n) m = fsum μ₁.w m :=
      fsum_congr (fun i _ => by rw [μ₂.sum_one]; grind)
    rw [hcongr, μ₁.sum_one]

theorem flatProd_expect {m n : Nat} (hn : 0 < n)
    (μ₁ : ProbMeasure R m) (μ₂ : ProbMeasure R n) (f : Nat → R) :
    expect (flatProdMeasure hn μ₁ μ₂) f =
    prodExpect μ₁ μ₂ (fun i j => f (i * n + j)) := by
  unfold expect prodExpect flatProdMeasure
  dsimp only
  have hsplit : ∀ a : Nat,
      fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n) * f k) (a * n) =
      fsum (fun i => μ₁.w i * fsum (fun j => μ₂.w j * f (i * n + j)) n) a := by
    intro a
    induction a with
    | zero => simp only [Nat.zero_mul, fsum]
    | succ q ih =>
      have hstep : ∀ r : Nat, r ≤ n →
          fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n) * f k) (q * n + r) =
          fsum (fun k => μ₁.w (k / n) * μ₂.w (k % n) * f k) (q * n) +
          μ₁.w q * fsum (fun j => μ₂.w j * f (q * n + j)) r := by
        intro r hr
        induction r with
        | zero => simp only [Nat.add_zero, fsum]; grind
        | succ r' ihr =>
          have hr' : r' < n := Nat.lt_of_succ_le hr
          have hdiv : (q * n + r') / n = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr', Nat.zero_add]
          have hmod : (q * n + r') % n = r' := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
          rw [Nat.add_succ]
          simp only [fsum]
          rw [ihr (Nat.le_of_lt hr'), hdiv, hmod]
          grind
      have hmul : (q + 1) * n = q * n + n := Nat.succ_mul q n
      rw [hmul, hstep n (Nat.le_refl n), ih]
      simp only [fsum]
  exact hsplit m

/-- Flattened product Dirichlet space `D₁ ⊗ D₂` on `m * n` states. -/
def flatProdDirichlet {m n : Nat} (hn : 0 < n)
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n) : DirichletSpace R (m * n) where
  μ := flatProdMeasure hn D₁.μ D₂.μ
  E := fun h => prodDirichlet D₁ D₂ (fun i j => h (i * n + j))
  E_nonneg := fun h => by
    unfold prodDirichlet
    have h1 := expect_nonneg D₁.μ (fun i _ => D₂.E_nonneg (fun j => h (i * n + j)))
    have h2 := expect_nonneg D₂.μ (fun j _ => D₁.E_nonneg (fun i => h (i * n + j)))
    grind
  E_const_zero := fun c => by
    unfold prodDirichlet
    have h1 : expect D₁.μ (fun _ => D₂.E (fun _ => c)) = 0 := by
      rw [D₂.E_const_zero, expect_const]
    have h2 : expect D₂.μ (fun _ => D₁.E (fun _ => c)) = 0 := by
      rw [D₁.E_const_zero, expect_const]
    rw [h1, h2]; grind

theorem flatProd_lsi (L : LogExpModel R) {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (D₁ : DirichletSpace R m) (D₂ : DirichletSpace R n)
    {α : R} (h1 : SatisfiesLSI L D₁ α) (h2 : SatisfiesLSI L D₂ α) :
    SatisfiesLSI L (flatProdDirichlet hn D₁ D₂) α := by
  refine ⟨h1.1, fun h hh => ?_⟩
  have hEnt : entropy L (flatProdMeasure hn D₁.μ D₂.μ) (fun k => h k * h k) =
      prodEntropy L D₁.μ D₂.μ (fun i j => h (i * n + j) * h (i * n + j)) := by
    unfold entropy prodEntropy
    rw [flatProd_expect hn D₁.μ D₂.μ (fun k => entTerm L (h k * h k)),
        flatProd_expect hn D₁.μ D₂.μ (fun k => h k * h k)]
  rw [show (flatProdDirichlet hn D₁ D₂).μ = flatProdMeasure hn D₁.μ D₂.μ from rfl]
  rw [hEnt]
  exact product_lsi_lower L hm hn D₁ D₂ h1 h2 h1.1 (by grind) (by grind)
    (fun i j => h (i * n + j))
    (fun i hi j hj => hh (i * n + j) (by
      have hle : i + 1 ≤ m := hi
      have hmul : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hle
      rw [Nat.succ_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i * n)) hmul))

/-- State count `n^(N+1)` defined structurally for zero-cast `N`-fold products. -/
def prodSize (n : Nat) : Nat → Nat
  | 0 => n
  | N + 1 => prodSize n N * n

theorem prodSize_pos {n : Nat} (hn : 0 < n) (N : Nat) : 0 < prodSize n N := by
  induction N with
  | zero => exact hn
  | succ k ih => exact Nat.mul_pos ih hn

theorem prodSize_eq_pow (n N : Nat) : prodSize n N = n ^ (N + 1) := by
  induction N with
  | zero => simp [prodSize]
  | succ k ih => simp [prodSize, ih, Nat.pow_succ]

/-- Inductive `N`-fold product space `D^{⊗ (N+1)}` with state count `prodSize n N = n^(N+1)`. -/
def iterProdSpace {n : Nat} (hn : 0 < n) (D : DirichletSpace R n) :
    (N : Nat) → DirichletSpace R (prodSize n N)
  | 0 => D
  | N + 1 => flatProdDirichlet hn (iterProdSpace hn D N) D

/-- Headline 30: Volume-independent N-fold product LSI preservation:
if a single-site space `D` satisfies LSI(`α`), then its `(N+1)`-fold product `D^{⊗(N+1)}`
satisfies LSI(`α`) with the EXACT SAME constant `α` for EVERY `N ≥ 0` (zero volume loss). -/
theorem iterated_product_lsi_volume_independent (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (D : DirichletSpace R n) {α : R} (hD : SatisfiesLSI L D α) :
    ∀ N : Nat, SatisfiesLSI L (iterProdSpace hn D N) α := by
  intro N
  induction N with
  | zero => exact hD
  | succ k ih =>
    exact flatProd_lsi L (prodSize_pos hn k) hn (iterProdSpace hn D k) D ih hD

/-- Headline 31: General finite-space `LSI ⇒ Poincaré` (`α · Var_μ(g) ≤ E(g)`),
proved WITHOUT calculus from `phi_lower_bound` and the Archimedean property `ArchField R`,
assuming only standard shift-and-scale invariance `E(1 + ε g) = ε^2 E(g)`. -/
theorem lsi_implies_poincare [ArchField R] (L : LogExpModel R) {n : Nat}
    (D : DirichletSpace R n) {α : R} (hLSI : SatisfiesLSI L D α)
    (hE_quad : ∀ (ε : R) (g : Nat → R), D.E (fun i => 1 + ε * g i) = ε * ε * D.E g)
    (g : Nat → R) (hmean : expect D.μ g = 0)
    (B : R) (hB_pos : 0 < B) (hB : ∀ i, i < n → -B ≤ g i ∧ g i ≤ B) :
    α * variance D.μ g ≤ D.E g := by
  let V := variance D.μ g
  have hV_eq : V = expect D.μ (fun i => g i * g i) := by
    change variance D.μ g = _
    rw [variance_eq_expect_sq_sub, hmean]; grind
  have hV_nonneg : 0 ≤ V := by
    rw [hV_eq]; exact expect_nonneg D.μ (fun i _ => sq_nonneg_of (g i))
  have hV_le_B2 : V ≤ B * B := by
    rw [hV_eq]
    have hpt : ∀ i, i < n → g i * g i ≤ B * B := by
      intro i hi
      have ⟨hlo, hhi⟩ := hB i hi
      have h1 : 0 ≤ (B - g i) * (B + g i) := mul_nonneg_of (by grind) (by grind)
      grind
    have := expect_mono D.μ hpt
    rwa [expect_const] at this
  have hstep : ∀ ε : R, 0 < ε → ε * B ≤ (1 : R) / 4 →
      2 * (1 - ε * B) * (α * V) ≤ (2 + 7 * (ε * B)) * D.E g := by
    intro ε hε hεB
    let h : Nat → R := fun i => 1 + ε * g i
    have hh_pos : ∀ i, i < n → 0 < h i := by
      intro i hi
      have ⟨hlo, _⟩ := hB i hi
      have h1 := mul_le_mul_left_of hlo (by grind : 0 ≤ ε)
      grind
    let Z : R := expect D.μ (fun i => h i * h i)
    have hZ_eq : Z = 1 + ε * ε * V := by
      change expect D.μ (fun i => (1 + ε * g i) * (1 + ε * g i)) = _
      have hc : expect D.μ (fun i => (1 + ε * g i) * (1 + ε * g i)) =
          expect D.μ (fun i => (1 + (2 * ε) * g i) + (ε * ε) * (g i * g i)) :=
        expect_congr D.μ (fun i _ => by grind)
      rw [hc, expect_add, expect_add, expect_const, expect_mul_left, expect_mul_left, hmean, ← hV_eq]
      grind
    have hZ_ge1 : 1 ≤ Z := by
      have hε2 := mul_nonneg_of (sq_nonneg_of ε) hV_nonneg
      grind
    have hZ_pos : 0 < Z := by grind
    let M : R := 2 * (ε * B) + (ε * B) * (ε * B)
    have hM_nonneg : 0 ≤ M := by
      have h1 := mul_pos_of hε hB_pos
      have h2 := sq_nonneg_of (ε * B)
      grind
    let u : Nat → R := fun i => (h i * h i) / Z - 1
    have hu_gt : ∀ i, i < n → -1 < u i := by
      intro i hi
      have hp : 0 < (h i * h i) / Z := div_pos_of (mul_pos_of (hh_pos i hi) (hh_pos i hi)) hZ_pos
      grind
    have hu_le_M : ∀ i, i < n → u i ≤ M := by
      intro i hi
      have ⟨_, hhi⟩ := hB i hi
      have hgi : ε * g i ≤ ε * B := mul_le_mul_left_of hhi (by grind : 0 ≤ ε)
      have hsq_le : h i * h i ≤ (1 + ε * B) * (1 + ε * B) := by
        have h1 : 0 < h i := hh_pos i hi
        have h2 := mul_le_mul_right_of (by grind : h i ≤ 1 + ε * B) (by grind : 0 ≤ h i)
        have h3 := mul_le_mul_left_of (by grind : h i ≤ 1 + ε * B) (by grind : 0 ≤ 1 + ε * B)
        grind
      have hdiv_le : (h i * h i) / Z ≤ h i * h i := by
        rw [div_le_iff_of hZ_pos]
        have hhi_nn : 0 ≤ h i * h i := sq_nonneg_of (h i)
        have h1 := mul_le_mul_left_of hZ_ge1 hhi_nn
        grind
      grind
    have hEnt_eq : entropy L D.μ (fun i => h i * h i) =
        Z * expect D.μ (fun i => (1 + u i) * L.log (1 + u i) - u i) := by
      unfold entropy
      have hu_mean : expect D.μ u = 0 := by
        have h1 : expect D.μ u = expect D.μ (fun i => (1 / Z) * (h i * h i) - 1) :=
          expect_congr D.μ (fun i _ => by grind)
        rw [h1, expect_sub, expect_mul_left, expect_const]
        have hZne : Z ≠ 0 := by grind
        grind
      rw [expect_sub, hu_mean]
      have h2 : expect D.μ (fun i => entTerm L (h i * h i)) - Z * L.log Z =
          expect D.μ (fun i => h i * h i * L.log (h i * h i) - (L.log Z) * (h i * h i)) := by
        rw [expect_sub, expect_mul_left]
        have hc : expect D.μ (fun i => entTerm L (h i * h i)) =
            expect D.μ (fun i => h i * h i * L.log (h i * h i)) :=
          expect_congr D.μ (fun i hi => entTerm_pos L (mul_pos_of (hh_pos i hi) (hh_pos i hi)))
        rw [hc]; grind
      rw [h2]
      have h3 : Z * (expect D.μ (fun i => (1 + u i) * L.log (1 + u i)) - 0) =
          expect D.μ (fun i => Z * ((1 + u i) * L.log (1 + u i))) := by
        have hsub0 : expect D.μ (fun i => (1 + u i) * L.log (1 + u i)) - 0 =
            expect D.μ (fun i => (1 + u i) * L.log (1 + u i)) := by grind
        rw [hsub0, expect_mul_left]
      rw [h3]
      exact expect_congr D.μ (fun i hi => by
        have h1u : 1 + u i = (h i * h i) / Z := by grind
        rw [h1u, log_div L (mul_pos_of (hh_pos i hi) (hh_pos i hi)) hZ_pos]
        have hZne : Z ≠ 0 := by grind
        grind)
    have hEnt_lb : (Z / (2 + M)) * expect D.μ (fun i => u i * u i) ≤
        entropy L D.μ (fun i => h i * h i) := by
      rw [hEnt_eq]
      have hpt : ∀ i, i < n → (u i * u i) / (2 + M) ≤ (1 + u i) * L.log (1 + u i) - u i :=
        fun i hi => phi_lower_bound L (hu_gt i hi) (hu_le_M i hi) hM_nonneg
      have havg := expect_mono D.μ hpt
      have hlhs : expect D.μ (fun i => (u i * u i) / (2 + M)) =
          (1 / (2 + M)) * expect D.μ (fun i => u i * u i) := by
        rw [← expect_mul_left]
        exact expect_congr D.μ (fun i _ => by grind)
      rw [hlhs] at havg
      have hmul := mul_le_mul_left_of havg (by grind : 0 ≤ Z)
      have h2Mne : 2 + M ≠ 0 := by grind
      grind
    have hu2_eq : Z * Z * expect D.μ (fun i => u i * u i) =
        expect D.μ (fun i => (2 * ε * g i + ε * ε * (g i * g i - V)) *
                              (2 * ε * g i + ε * ε * (g i * g i - V))) := by
      rw [← expect_mul_left]
      exact expect_congr D.μ (fun i _ => by
        have hZu : Z * u i = 2 * ε * g i + ε * ε * (g i * g i - V) := by
          have hZne : Z ≠ 0 := by grind
          change Z * ((h i * h i) / Z - 1) = _
          rw [hZ_eq]
          grind
        grind)
    have hquad_lb : 4 * (ε * ε) * (1 - ε * B) * V ≤
        expect D.μ (fun i => (2 * ε * g i + ε * ε * (g i * g i - V)) *
                              (2 * ε * g i + ε * ε * (g i * g i - V))) := by
      have hexp : expect D.μ (fun i => (2 * ε * g i + ε * ε * (g i * g i - V)) *
                              (2 * ε * g i + ε * ε * (g i * g i - V))) =
          4 * (ε * ε) * V + 4 * (ε * ε * ε) * expect D.μ (fun i => g i * (g i * g i)) +
          (ε * ε * ε * ε) * expect D.μ (fun i => (g i * g i - V) * (g i * g i - V)) := by
        have hc : expect D.μ (fun i => (2 * ε * g i + ε * ε * (g i * g i - V)) *
                              (2 * ε * g i + ε * ε * (g i * g i - V))) =
            expect D.μ (fun i => ((4 * (ε * ε)) * (g i * g i) +
              (4 * (ε * ε * ε)) * (g i * (g i * g i))) +
              ((-4 * (ε * ε * ε) * V) * g i +
              (ε * ε * ε * ε) * ((g i * g i - V) * (g i * g i - V)))) :=
          expect_congr D.μ (fun i _ => by grind)
        rw [hc, expect_add, expect_add, expect_add, expect_mul_left, expect_mul_left,
            expect_mul_left, expect_mul_left, hmean, ← hV_eq]
        grind
      rw [hexp]
      have hε4_nn : 0 ≤ ε * ε * ε * ε :=
        mul_nonneg_of (mul_nonneg_of (sq_nonneg_of ε) (by grind : 0 ≤ ε)) (by grind : 0 ≤ ε)
      have hterm4 : 0 ≤ (ε * ε * ε * ε) * expect D.μ (fun i => (g i * g i - V) * (g i * g i - V)) :=
        mul_nonneg_of hε4_nn (expect_nonneg D.μ (fun i _ => sq_nonneg_of _))
      have hg3 : -B * V ≤ expect D.μ (fun i => g i * (g i * g i)) := by
        have hpt : ∀ i, i < n → (-B) * (g i * g i) ≤ g i * (g i * g i) := by
          intro i hi
          exact mul_le_mul_right_of (hB i hi).1 (sq_nonneg_of (g i))
        have havg := expect_mono D.μ hpt
        rw [expect_mul_left, ← hV_eq] at havg
        grind
      have hε3_pos : 0 ≤ 4 * (ε * ε * ε) := by
        have := mul_pos_of (mul_pos_of hε hε) hε; grind
      have hmul3 := mul_le_mul_left_of hg3 hε3_pos
      grind
    have hLSI_h := hLSI.2 h hh_pos
    rw [hE_quad ε g] at hLSI_h
    have h2M_pos : 0 < 2 + M := by grind
    have hZ2M_pos : 0 < Z * (2 + M) := mul_pos_of hZ_pos h2M_pos
    have hcomb1 : 4 * (ε * ε) * (1 - ε * B) * V ≤ Z * (2 + M) * ((2 / α) * (ε * ε * D.E g)) := by
      have h1 := mul_le_mul_left_of (by grind : (Z / (2 + M)) * expect D.μ (fun i => u i * u i) ≤
          (2 / α) * (ε * ε * D.E g)) (by grind : 0 ≤ Z * (2 + M))
      have hlhs : Z * (2 + M) * ((Z / (2 + M)) * expect D.μ (fun i => u i * u i)) =
          Z * Z * expect D.μ (fun i => u i * u i) := by
        have h2Mne : 2 + M ≠ 0 := by grind
        grind
      rw [hlhs, hu2_eq] at h1
      grind
    have hα_pos := hLSI.1
    have hcomb2 := mul_le_mul_left_of hcomb1 (by grind : 0 ≤ α)
    have h2ε2 : 0 < 2 * (ε * ε) := mul_pos_of (by grind) (mul_pos_of hε hε)
    have hdiv_step : 2 * (1 - ε * B) * (α * V) ≤ Z * (2 + M) * D.E g := by
      have hαne : α ≠ 0 := by grind
      have h2ε2ne : 2 * (ε * ε) ≠ 0 := by grind
      have hlhs : 4 * (ε * ε) * (1 - ε * B) * V * α = (2 * (ε * ε)) * (2 * (1 - ε * B) * (α * V)) := by grind
      have hrhs : α * (Z * (2 + M) * ((2 / α) * (ε * ε * D.E g))) = (2 * (ε * ε)) * (Z * (2 + M) * D.E g) := by grind
      have hmid : (2 * (ε * ε)) * (2 * (1 - ε * B) * (α * V)) ≤ (2 * (ε * ε)) * (Z * (2 + M) * D.E g) := by
        have hcomm : α * (4 * (ε * ε) * (1 - ε * B) * V) = 4 * (ε * ε) * (1 - ε * B) * V * α := by grind
        rw [← hlhs, ← hrhs, ← hcomm]; exact hcomb2
      have hinv := inv_pos_of h2ε2
      have hm := mul_le_mul_left_of hmid (by grind : 0 ≤ (2 * (ε * ε))⁻¹)
      have hcl : (2 * (ε * ε))⁻¹ * ((2 * (ε * ε)) * (2 * (1 - ε * B) * (α * V))) = 2 * (1 - ε * B) * (α * V) := by grind
      have hcr : (2 * (ε * ε))⁻¹ * ((2 * (ε * ε)) * (Z * (2 + M) * D.E g)) = Z * (2 + M) * D.E g := by grind
      rw [hcl, hcr] at hm
      exact hm
    have hεB_nn : 0 ≤ ε * B := by have := mul_pos_of hε hB_pos; grind
    have hZ_ub : Z ≤ 1 + ε * B := by
      have hε2V : ε * ε * V ≤ (ε * B) * (ε * B) := by
        have := mul_le_mul_left_of hV_le_B2 (sq_nonneg_of ε)
        grind
      have hsq_le : (ε * B) * (ε * B) ≤ ε * B := by
        have := mul_le_mul_right_of (by grind : ε * B ≤ 1) hεB_nn
        grind
      grind
    have h2M_ub : 2 + M ≤ 2 + 3 * (ε * B) := by
      have hsq_le : (ε * B) * (ε * B) ≤ ε * B := by
        have := mul_le_mul_right_of (by grind : ε * B ≤ 1) hεB_nn
        grind
      grind
    have hprod_ub : Z * (2 + M) ≤ 2 + 7 * (ε * B) := by
      have h1 := mul_le_mul_right_of hZ_ub (by grind : 0 ≤ 2 + M)
      have h2 := mul_le_mul_left_of h2M_ub (by grind : 0 ≤ 1 + ε * B)
      have h3 : 3 * ((ε * B) * (ε * B)) ≤ 2 * (ε * B) := by
        have hsq := mul_le_mul_right_of hεB hεB_nn
        grind
      have h4 : (1 + ε * B) * (2 + 3 * (ε * B)) ≤ 2 + 7 * (ε * B) := by
        have hexp : (1 + ε * B) * (2 + 3 * (ε * B)) = 2 + 5 * (ε * B) + 3 * ((ε * B) * (ε * B)) := by grind
        rw [hexp]; grind
      exact Std.IsPreorder.le_trans _ _ _ (Std.IsPreorder.le_trans _ _ _ h1 h2) h4
    have hEg_nn := D.E_nonneg g
    have hfinal := mul_le_mul_right_of hprod_ub hEg_nn
    exact Std.IsPreorder.le_trans _ _ _ hdiv_step hfinal
  by_cases hgoal : α * V ≤ D.E g
  · exact hgoal
  · exfalso
    have hgap : 0 < α * V - D.E g := by grind
    have hEg_nn := D.E_nonneg g
    have hαV_nn : 0 ≤ α * V := mul_nonneg_of (by have := hLSI.1; grind) hV_nonneg
    let K : R := B * (2 * (α * V) + 7 * D.E g + 1)
    have hK_pos : 0 < K := mul_pos_of hB_pos (by grind)
    let T : R := K / (α * V - D.E g) + 4 * B
    obtain ⟨m, hm_gt⟩ := ArchField.exists_nat_gt T
    have hm_pos_R : (0 : R) < natR (m + 1) := natR_pos (Nat.succ_pos m)
    have hm_gt' : T < (natR (m + 1) : R) := by
      have hsucc : (natR (m + 1) : R) = (natR m : R) + 1 := rfl
      grind
    let ε : R := 1 / natR (m + 1)
    have hε_pos : 0 < ε := div_pos_of (by grind) hm_pos_R
    have hεB_le : ε * B ≤ (1 : R) / 4 := by
      have h4B_lt : 4 * B < natR (m + 1) := by
        have hposK : 0 < K / (α * V - D.E g) := div_pos_of hK_pos hgap
        grind
      have h1 := (div_lt_iff_of hm_pos_R).mpr (by grind : 4 * B < 1 * natR (m + 1))
      have h2 : 4 * (ε * B) = (4 * B) / natR (m + 1) := by grind
      grind
    have hεK_lt : ε * K < α * V - D.E g := by
      have hlt1 : K / (α * V - D.E g) < natR (m + 1) := by grind
      have h1 := (div_lt_iff_of hgap).mp hlt1
      have h2 := (div_lt_iff_of hm_pos_R).mpr (by grind : K < (α * V - D.E g) * natR (m + 1))
      have h3 : ε * K = K / natR (m + 1) := by grind
      grind
    have hbound := hstep ε hε_pos hεB_le
    -- hbound says 2*(α*V - D.E g) ≤ ε * B * (2*α*V + 7*D.E g) ≤ ε * K < α*V - D.E g
    have hεB_pos : 0 < ε * B := mul_pos_of hε_pos hB_pos
    grind

end ProductTensorization

end LsiHerbstObstructionsV2
