import EntropyTensorizationLSI

/-!
# HerbstConcentration

Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 2A for `ARR-2026-3TG8KQ8WTF9M4SP7` (v2):
- Reversible finite Markov chains `RevChain R n`, discrete Dirichlet form `chainDirichlet`,
  and exact quadratic scaling `E(1 + ε g) = ε^2 E(g)` (connecting directly to `lsi_implies_poincare`).
- Exact algebraic Herbst entropy identity `Ent_μ(exp(λ f)) = Z(λ) * (λ m(λ) - ψ(λ))`.
- Zero-calculus discrete edge-Lipschitz exponential energy bound
  `E_C(exp(λ f / 2)) ≤ (λ^2 L^2 / 8) Z(λ)` proved from `exp_sq_diff_le` + detailed balance.
- Exact Herbst differential bounds (both discrete edge-Lipschitz `L^2 / (4 α)` and continuum
  diffusion `L^2 / (2 α)` conventions), exact finite-grid telescoping Herbst integration,
  1D MVT Herbst MGF bounds, exponential Markov tail, and sharp Chernoff sub-Gaussian tails
  `exp(-α r^2 / L^2)` (discrete) and `exp(-α r^2 / (2 L^2))` (continuum), plus two-sided tails.
- Poincaré-only Bobkov–Ledoux 1-step and m-step iterated MGF recurrence `Z(λ) ≤ (1 - θ)^{-1} Z(λ/2)^2`.
-/

namespace LsiHerbstObstructionsV2

open Classical

section ReversibleChains

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Finite reversible Markov chain `(μ, P)` on `{0, …, n-1}`. -/
structure RevChain (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (n : Nat) where
  μ : ProbMeasure R n
  P : Nat → Nat → R
  P_nonneg : ∀ i, i < n → ∀ j, j < n → 0 ≤ P i j
  row_sum_one : ∀ i, i < n → fsum (fun j => P i j) n = 1
  detailed_balance : ∀ i, i < n → ∀ j, j < n → μ.w i * P i j = μ.w j * P j i

/-- Discrete Dirichlet form `E_C(h) = (1/2) ∑_i ∑_j μ(i) P(i,j) (h(i) - h(j))^2`. -/
def chainDirichlet {n : Nat} (C : RevChain R n) (h : Nat → R) : R :=
  (1 / 2) * fsum (fun i => fsum (fun j =>
    C.μ.w i * C.P i j * ((h i - h j) * (h i - h j))) n) n

theorem chainDirichlet_nonneg {n : Nat} (C : RevChain R n) (h : Nat → R) :
    0 ≤ chainDirichlet C h := by
  unfold chainDirichlet
  apply mul_nonneg_of (by grind)
  apply fsum_nonneg
  intro i hi
  apply fsum_nonneg
  intro j hj
  have hμ := C.μ.pos i hi
  have hP := C.P_nonneg i hi j hj
  exact mul_nonneg_of (mul_nonneg_of (by grind) hP) (sq_nonneg_of (h i - h j))

theorem chainDirichlet_const_zero {n : Nat} (C : RevChain R n) (c : R) :
    chainDirichlet C (fun _ => c) = 0 := by
  unfold chainDirichlet
  have h0 : fsum (fun i => fsum (fun j =>
      C.μ.w i * C.P i j * ((c - c) * (c - c))) n) n = 0 := by
    have h1 : fsum (fun i => fsum (fun j =>
        C.μ.w i * C.P i j * ((c - c) * (c - c))) n) n =
        fsum (fun _ => (0 : R)) n :=
      fsum_congr (fun i _ => by
        have h2 : fsum (fun j => C.μ.w i * C.P i j * ((c - c) * (c - c))) n =
            fsum (fun _ => (0 : R)) n :=
          fsum_congr (fun j _ => by grind)
        rw [h2, fsum_const]; grind)
    rw [h1, fsum_const]; grind
  rw [h0]; grind

theorem chainDirichlet_quad {n : Nat} (C : RevChain R n) (ε : R) (g : Nat → R) :
    chainDirichlet C (fun i => 1 + ε * g i) = ε * ε * chainDirichlet C g := by
  unfold chainDirichlet
  have h1 : fsum (fun i => fsum (fun j =>
      C.μ.w i * C.P i j * (((1 + ε * g i) - (1 + ε * g j)) * ((1 + ε * g i) - (1 + ε * g j)))) n) n =
      (ε * ε) * fsum (fun i => fsum (fun j =>
      C.μ.w i * C.P i j * ((g i - g j) * (g i - g j))) n) n := by
    rw [← fsum_mul_left]
    apply fsum_congr; intro i _
    rw [← fsum_mul_left]
    apply fsum_congr; intro j _
    grind
  rw [h1]; grind

/-- View a reversible finite Markov chain as a `DirichletSpace`. -/
def RevChain.toDirichletSpace {n : Nat} (C : RevChain R n) : DirichletSpace R n where
  μ := C.μ
  E := chainDirichlet C
  E_nonneg := chainDirichlet_nonneg C
  E_const_zero := chainDirichlet_const_zero C

/-- Indicator probability `P_μ(ev) = ∑_{i < n, ev i} μ(i)`. -/
noncomputable def probEvent {n : Nat} (μ : ProbMeasure R n) (ev : Nat → Prop) : R :=
  expect μ (fun i => if ev i then 1 else 0)

theorem probEvent_nonneg {n : Nat} (μ : ProbMeasure R n) (ev : Nat → Prop) :
    0 ≤ probEvent μ ev :=
  expect_nonneg μ (fun i _ => by by_cases h : ev i <;> simp [h]; grind)

theorem probEvent_union_le {n : Nat} (μ : ProbMeasure R n) (ev1 ev2 : Nat → Prop) :
    probEvent μ (fun i => ev1 i ∨ ev2 i) ≤ probEvent μ ev1 + probEvent μ ev2 := by
  unfold probEvent
  rw [← expect_add]
  apply expect_mono μ
  intro i _
  by_cases h1 : ev1 i <;> by_cases h2 : ev2 i <;> simp [h1, h2] <;> grind

/-- Moment generating function `Z(λ) = E_μ[exp(λ f)]`. -/
def mgf (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) (lam : R) : R :=
  expect μ (fun i => L.exp (lam * f i))

/-- Cumulant generating function `ψ(λ) = log E_μ[exp(λ f)]`. -/
def cgf (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) (lam : R) : R :=
  L.log (mgf L μ f lam)

/-- Exponentially tilted mean `m(λ) = E_μ[f exp(λ f)] / Z(λ)` (equals `ψ'(λ)`). -/
def tiltedMean (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) (lam : R) : R :=
  expect μ (fun i => f i * L.exp (lam * f i)) / mgf L μ f lam

theorem mgf_pos (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) (lam : R) :
    0 < mgf L μ f lam :=
  expect_pos μ hn (fun i _ => L.exp_pos (lam * f i))

theorem mgf_zero (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) :
    mgf L μ f 0 = 1 := by
  unfold mgf
  have hc : expect μ (fun i => L.exp (0 * f i)) = expect μ (fun _ => (1 : R)) :=
    expect_congr μ (fun i _ => by
      have h0 : (0 : R) * f i = 0 := by grind
      rw [h0, exp_zero L])
  rw [hc, expect_const]

theorem cgf_zero (L : LogExpModel R) {n : Nat} (μ : ProbMeasure R n) (f : Nat → R) :
    cgf L μ f 0 = 0 := by
  unfold cgf; rw [mgf_zero L μ f, log_one L]

/-- Headline 32: Exact algebraic Herbst entropy identity:
`Ent_μ(exp(λ f)) = Z(λ) * (λ * m(λ) - ψ(λ))`. -/
theorem entropy_exp_identity (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) (lam : R) :
    entropy L μ (fun i => L.exp (lam * f i)) =
      mgf L μ f lam * (lam * tiltedMean L μ f lam - cgf L μ f lam) := by
  unfold entropy cgf tiltedMean mgf
  have hZpos : 0 < expect μ (fun i => L.exp (lam * f i)) :=
    expect_pos μ hn (fun i _ => L.exp_pos (lam * f i))
  have hZne : expect μ (fun i => L.exp (lam * f i)) ≠ 0 := by grind
  have h1 : expect μ (fun i => entTerm L (L.exp (lam * f i))) =
      lam * expect μ (fun i => f i * L.exp (lam * f i)) := by
    rw [← expect_mul_left]
    apply expect_congr μ; intro i _
    rw [entTerm_pos L (L.exp_pos _), L.log_exp]
    grind
  rw [h1]
  grind

/-- Edge-`L`-Lipschitz condition on a reversible chain `C`: `|f(i) - f(j)| ≤ L` whenever `P(i,j) > 0`. -/
def EdgeLipschitz {n : Nat} (C : RevChain R n) (f : Nat → R) (Lip : R) : Prop :=
  0 ≤ Lip ∧ ∀ i, i < n → ∀ j, j < n → 0 < C.P i j →
    (f i - f j) * (f i - f j) ≤ Lip * Lip

/-- Headline 33: Zero-calculus discrete exponential Lipschitz energy bound:
for any reversible finite Markov chain `C` and edge-`L`-Lipschitz observable `f`,
`E_C(exp(λ f / 2)) ≤ (λ^2 L^2 / 8) * Z(λ)`. -/
theorem discrete_dirichlet_exp_lipschitz_bound (L : LogExpModel R) {n : Nat}
    (C : RevChain R n) {f : Nat → R} {Lip : R} (hf : EdgeLipschitz C f Lip) (lam : R) :
    chainDirichlet C (fun i => L.exp ((lam / 2) * f i)) ≤
      ((lam * lam * (Lip * Lip)) / 8) * mgf L C.μ f lam := by
  unfold chainDirichlet mgf
  have hterm : ∀ i, i < n → ∀ j, j < n →
      C.μ.w i * C.P i j *
        ((L.exp ((lam / 2) * f i) - L.exp ((lam / 2) * f j)) *
         (L.exp ((lam / 2) * f i) - L.exp ((lam / 2) * f j))) ≤
      ((lam * lam * (Lip * Lip)) / 8) *
        (C.μ.w i * C.P i j * L.exp (lam * f i) + C.μ.w i * C.P i j * L.exp (lam * f j)) := by
    intro i hi j hj
    have hμ := C.μ.pos i hi
    have hP := C.P_nonneg i hi j hj
    by_cases hPpos : 0 < C.P i j
    · have hsec := exp_sq_diff_le L ((lam / 2) * f i) ((lam / 2) * f j)
      have h2i : 2 * ((lam / 2) * f i) = lam * f i := by grind
      have h2j : 2 * ((lam / 2) * f j) = lam * f j := by grind
      rw [h2i, h2j] at hsec
      have hlip := hf.2 i hi j hj hPpos
      have hdiff_le : (((lam / 2) * f i - (lam / 2) * f j) *
                       ((lam / 2) * f i - (lam / 2) * f j)) / 2 ≤
          (lam * lam * (Lip * Lip)) / 8 := by
        have hl2 := mul_le_mul_left_of hlip (sq_nonneg_of lam)
        have h1 : ((lam / 2) * f i - (lam / 2) * f j) *
                  ((lam / 2) * f i - (lam / 2) * f j) =
            (lam * lam * ((f i - f j) * (f i - f j))) / 4 := by grind
        rw [h1]
        have h2 : (lam * lam * ((f i - f j) * (f i - f j))) / 4 / 2 =
            (lam * lam * ((f i - f j) * (f i - f j))) / 8 := by grind
        rw [h2]
        exact div_le_div_right_of hl2 (by grind)
      have hesum_nn : 0 ≤ L.exp (lam * f i) + L.exp (lam * f j) := by
        have := L.exp_pos (lam * f i); have := L.exp_pos (lam * f j); grind
      have hmid := mul_le_mul_right_of hdiff_le hesum_nn
      have hcomb : (L.exp ((lam / 2) * f i) - L.exp ((lam / 2) * f j)) *
          (L.exp ((lam / 2) * f i) - L.exp ((lam / 2) * f j)) ≤
          ((lam * lam * (Lip * Lip)) / 8) * (L.exp (lam * f i) + L.exp (lam * f j)) := by grind
      have hw_nn : 0 ≤ C.μ.w i * C.P i j := mul_nonneg_of (by grind) hP
      have hmul := mul_le_mul_left_of hcomb hw_nn
      grind
    · have hP0 : C.P i j = 0 := by grind
      rw [hP0]; grind
  have hsum_le := fsum_mono (fun i hi => fsum_mono (fun j hj => hterm i hi j hj))
  -- Evaluate the double sum on the RHS via row_sum_one and detailed_balance
  have hrhs_eval :
      fsum (fun i => fsum (fun j => ((lam * lam * (Lip * Lip)) / 8) *
        (C.μ.w i * C.P i j * L.exp (lam * f i) + C.μ.w i * C.P i j * L.exp (lam * f j))) n) n =
      ((lam * lam * (Lip * Lip)) / 8) * (2 * expect C.μ (fun i => L.exp (lam * f i))) := by
    have hpull :
        fsum (fun i => fsum (fun j => ((lam * lam * (Lip * Lip)) / 8) *
          (C.μ.w i * C.P i j * L.exp (lam * f i) + C.μ.w i * C.P i j * L.exp (lam * f j))) n) n =
        ((lam * lam * (Lip * Lip)) / 8) *
          (fsum (fun i => fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f i)) n) n +
           fsum (fun i => fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f j)) n) n) := by
      rw [← fsum_add, ← fsum_mul_left]
      apply fsum_congr; intro i _
      rw [← fsum_add, ← fsum_mul_left]
    rw [hpull]
    have hpart1 : fsum (fun i => fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f i)) n) n =
        expect C.μ (fun i => L.exp (lam * f i)) := by
      unfold expect
      apply fsum_congr; intro i hi
      have hinner : fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f i)) n =
          (C.μ.w i * L.exp (lam * f i)) * fsum (fun j => C.P i j) n := by
        rw [← fsum_mul_left]
        exact fsum_congr (fun j _ => by grind)
      rw [hinner, C.row_sum_one i hi]; grind
    have hpart2 : fsum (fun i => fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f j)) n) n =
        expect C.μ (fun j => L.exp (lam * f j)) := by
      have hdb : fsum (fun i => fsum (fun j => C.μ.w i * C.P i j * L.exp (lam * f j)) n) n =
          fsum (fun i => fsum (fun j => C.μ.w j * C.P j i * L.exp (lam * f j)) n) n :=
        fsum_congr (fun i hi => fsum_congr (fun j hj => by rw [C.detailed_balance i hi j hj]))
      rw [hdb, fsum_swap]
      unfold expect
      apply fsum_congr; intro j hj
      have hinner : fsum (fun i => C.μ.w j * C.P j i * L.exp (lam * f j)) n =
          (C.μ.w j * L.exp (lam * f j)) * fsum (fun i => C.P j i) n := by
        rw [← fsum_mul_left]
        exact fsum_congr (fun i _ => by grind)
      rw [hinner, C.row_sum_one j hj]; grind
    rw [hpart1, hpart2]; grind
  rw [hrhs_eval] at hsum_le
  have hhalf := mul_le_mul_left_of hsum_le (by grind : (0 : R) ≤ 1 / 2)
  grind

/-- Headline 34: Discrete Herbst differential quotient bound:
LSI(`α`) on a reversible chain `C` + edge-`L`-Lipschitz `f` implies
`(λ m(λ) - ψ(λ)) / λ^2 ≤ L^2 / (4 α)` for all `λ > 0`. -/
theorem herbst_differential_bound_discrete (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (C : RevChain R n) {α : R} (hLSI : SatisfiesLSI L C.toDirichletSpace α)
    {f : Nat → R} {Lip : R} (hf : EdgeLipschitz C f Lip) {lam : R} (hlam : 0 < lam) :
    (lam * tiltedMean L C.μ f lam - cgf L C.μ f lam) / (lam * lam) ≤ (Lip * Lip) / (4 * α) := by
  let h : Nat → R := fun i => L.exp ((lam / 2) * f i)
  have hh_sq : (fun i => h i * h i) = (fun i => L.exp (lam * f i)) := by
    funext i
    change L.exp ((lam / 2) * f i) * L.exp ((lam / 2) * f i) = L.exp (lam * f i)
    rw [← L.exp_add]
    have : (lam / 2) * f i + (lam / 2) * f i = lam * f i := by grind
    rw [this]
  have h1 := hLSI.2 h (fun i _ => L.exp_pos _)
  change entropy L C.μ (fun i => h i * h i) ≤ (2 / α) * chainDirichlet C h at h1
  rw [hh_sq, entropy_exp_identity L hn C.μ f lam] at h1
  have h2 := discrete_dirichlet_exp_lipschitz_bound L C hf lam
  have hα_pos := hLSI.1
  have h2α_nn : 0 ≤ 2 / α := div_nonneg_of (by grind) hα_pos
  have h3 := mul_le_mul_left_of h2 h2α_nn
  have hZpos := mgf_pos L hn C.μ f lam
  have hlam2 : 0 < lam * lam := mul_pos_of hlam hlam
  have hcomb : mgf L C.μ f lam * (lam * tiltedMean L C.μ f lam - cgf L C.μ f lam) ≤
      ((2 / α) * ((lam * lam * (Lip * Lip)) / 8)) * mgf L C.μ f lam := by grind
  have hcancel : lam * tiltedMean L C.μ f lam - cgf L C.μ f lam ≤
      (lam * lam) * ((Lip * Lip) / (4 * α)) := by
    have hinv := inv_pos_of hZpos
    have hm := mul_le_mul_right_of hcomb (by grind : 0 ≤ (mgf L C.μ f lam)⁻¹)
    have hZne : mgf L C.μ f lam ≠ 0 := by grind
    have hαne : α ≠ 0 := by grind
    grind
  exact (div_le_iff_of hlam2).mpr (by grind)

/-- Headline 35: Continuum-convention Herbst differential quotient bound:
under LSI(`α`) and the diffusion carré-du-champ energy bound
`E(exp(λ f / 2)) ≤ (λ^2 L^2 / 4) Z(λ)`, one gets
`(λ m(λ) - ψ(λ)) / λ^2 ≤ L^2 / (2 α)` for all `λ > 0` (exact factor-of-2 convention match with `N(0,1)`). -/
theorem herbst_differential_bound_continuum (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (D : DirichletSpace R n) {α : R} (hLSI : SatisfiesLSI L D α)
    {f : Nat → R} {Lip : R} {lam : R} (hlam : 0 < lam)
    (hE_diff : D.E (fun i => L.exp ((lam / 2) * f i)) ≤ ((lam * lam * (Lip * Lip)) / 4) * mgf L D.μ f lam) :
    (lam * tiltedMean L D.μ f lam - cgf L D.μ f lam) / (lam * lam) ≤ (Lip * Lip) / (2 * α) := by
  let h : Nat → R := fun i => L.exp ((lam / 2) * f i)
  have hh_sq : (fun i => h i * h i) = (fun i => L.exp (lam * f i)) := by
    funext i
    change L.exp ((lam / 2) * f i) * L.exp ((lam / 2) * f i) = L.exp (lam * f i)
    rw [← L.exp_add]
    have : (lam / 2) * f i + (lam / 2) * f i = lam * f i := by grind
    rw [this]
  have h1 := hLSI.2 h (fun i _ => L.exp_pos _)
  rw [hh_sq, entropy_exp_identity L hn D.μ f lam] at h1
  have hα_pos := hLSI.1
  have h2α_nn : 0 ≤ 2 / α := div_nonneg_of (by grind) hα_pos
  have h3 := mul_le_mul_left_of hE_diff h2α_nn
  have hZpos := mgf_pos L hn D.μ f lam
  have hlam2 : 0 < lam * lam := mul_pos_of hlam hlam
  have hcomb : mgf L D.μ f lam * (lam * tiltedMean L D.μ f lam - cgf L D.μ f lam) ≤
      ((2 / α) * ((lam * lam * (Lip * Lip)) / 4)) * mgf L D.μ f lam := by grind
  have hcancel : lam * tiltedMean L D.μ f lam - cgf L D.μ f lam ≤
      (lam * lam) * ((Lip * Lip) / (2 * α)) := by
    have hinv := inv_pos_of hZpos
    have hm := mul_le_mul_right_of hcomb (by grind : 0 ≤ (mgf L D.μ f lam)⁻¹)
    have hZne : mgf L D.μ f lam ≠ 0 := by grind
    have hαne : α ≠ 0 := by grind
    have hlhs : mgf L D.μ f lam * (lam * tiltedMean L D.μ f lam - cgf L D.μ f lam) * (mgf L D.μ f lam)⁻¹ =
        lam * tiltedMean L D.μ f lam - cgf L D.μ f lam := by grind
    have hrhs : (2 / α) * ((lam * lam * (Lip * Lip)) / 4) * mgf L D.μ f lam * (mgf L D.μ f lam)⁻¹ =
        (lam * lam) * ((Lip * Lip) / (2 * α)) := by grind
    rw [hlhs, hrhs] at hm; exact hm
  exact (div_le_iff_of hlam2).mpr (by grind)

/-- Headline 36: Exact finite-grid telescoping Herbst integration:
on any partition `0 < t 0 < t 1 < … < t M = λ` whose secant increments satisfy the Herbst
quotient bound `K`, the centered CGF obeys the exact sub-Gaussian quadratic bound `K λ^2`. -/
theorem herbst_telescoping_mgf_bound (L : LogExpModel R) {n : Nat}
    (μ : ProbMeasure R n) (f : Nat → R) (K : R) (M : Nat) (t : Nat → R)
    (ht_pos : 0 < t M)
    (h0_anchor : cgf L μ f (t 0) / t 0 - expect μ f ≤ K * t 0)
    (hstep : ∀ k, k < M →
      cgf L μ f (t (k + 1)) / t (k + 1) - cgf L μ f (t k) / t k ≤ K * (t (k + 1) - t k)) :
    cgf L μ f (t M) - t M * expect μ f ≤ K * (t M * t M) := by
  have hsum := fsum_mono hstep
  rw [fsum_telescope (fun k => cgf L μ f (t k) / t k) M] at hsum
  have hrhs : fsum (fun k => K * (t (k + 1) - t k)) M = K * (t M - t 0) := by
    rw [fsum_mul_left, fsum_telescope t M]
  rw [hrhs] at hsum
  have hcomb : cgf L μ f (t M) / t M - expect μ f ≤ K * t M := by grind
  have hmul := mul_le_mul_left_of hcomb (by grind : 0 ≤ t M)
  have htne : t M ≠ 0 := by grind
  grind

/-- Headline 37: 1D Mean-Value Herbst MGF bound (discrete edge-Lipschitz convention):
given the 1D MVT bridge from the pointwise Herbst derivative bound to the secant slope of
`t ↦ ψ(t)/t` on `[0, λ]`, LSI(`α`) + edge-`L`-Lipschitz implies
`log E_μ[exp(λ (f - E_μ[f]))] ≤ λ^2 L^2 / (4 α)`. -/
theorem herbst_c1_mgf_bound_discrete (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (C : RevChain R n) {α : R} (hLSI : SatisfiesLSI L C.toDirichletSpace α)
    {f : Nat → R} {Lip : R} (hf : EdgeLipschitz C f Lip) {lam : R} (hlam : 0 < lam)
    (hmvt : ∃ ξ : R, 0 < ξ ∧
      cgf L C.μ f lam / lam - expect C.μ f ≤
        lam * ((ξ * tiltedMean L C.μ f ξ - cgf L C.μ f ξ) / (ξ * ξ))) :
    cgf L C.μ (fun i => f i - expect C.μ f) lam ≤ (lam * lam * (Lip * Lip)) / (4 * α) := by
  obtain ⟨ξ, hξ_pos, hsec⟩ := hmvt
  have hderiv := herbst_differential_bound_discrete L hn C hLSI hf hξ_pos
  have hmul1 := mul_le_mul_left_of hderiv (by grind : 0 ≤ lam)
  have hq : cgf L C.μ f lam / lam - expect C.μ f ≤ lam * ((Lip * Lip) / (4 * α)) := by grind
  have hmul2 := mul_le_mul_left_of hq (by grind : 0 ≤ lam)
  have hshift : cgf L C.μ (fun i => f i - expect C.μ f) lam =
      cgf L C.μ f lam - lam * expect C.μ f := by
    unfold cgf mgf
    have hfactor : expect C.μ (fun i => L.exp (lam * (f i - expect C.μ f))) =
        L.exp (-(lam * expect C.μ f)) * expect C.μ (fun i => L.exp (lam * f i)) := by
      rw [← expect_mul_left]
      apply expect_congr C.μ; intro i _
      have heq : lam * (f i - expect C.μ f) = -(lam * expect C.μ f) + lam * f i := by grind
      rw [heq, L.exp_add]
    rw [hfactor, L.log_mul (L.exp_pos _) (expect_pos C.μ hn (fun i _ => L.exp_pos _)), L.log_exp]
    grind
  rw [hshift]
  have hlamne : lam ≠ 0 := by grind
  have hαne : α ≠ 0 := by have := hLSI.1; grind
  grind

/-- Headline 38: 1D Mean-Value Herbst MGF bound (continuum diffusion convention):
`log E_μ[exp(λ (f - E_μ[f]))] ≤ λ^2 L^2 / (2 α)`. -/
theorem herbst_c1_mgf_bound_continuum (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (D : DirichletSpace R n) {α : R} (hLSI : SatisfiesLSI L D α)
    {f : Nat → R} {Lip : R} {lam : R} (hlam : 0 < lam)
    (hE_diff : ∀ t : R, 0 < t →
      D.E (fun i => L.exp ((t / 2) * f i)) ≤ ((t * t * (Lip * Lip)) / 4) * mgf L D.μ f t)
    (hmvt : ∃ ξ : R, 0 < ξ ∧
      cgf L D.μ f lam / lam - expect D.μ f ≤
        lam * ((ξ * tiltedMean L D.μ f ξ - cgf L D.μ f ξ) / (ξ * ξ))) :
    cgf L D.μ (fun i => f i - expect D.μ f) lam ≤ (lam * lam * (Lip * Lip)) / (2 * α) := by
  obtain ⟨ξ, hξ_pos, hsec⟩ := hmvt
  have hderiv := herbst_differential_bound_continuum L hn D hLSI hξ_pos (hE_diff ξ hξ_pos)
  have hmul1 := mul_le_mul_left_of hderiv (by grind : 0 ≤ lam)
  have hq : cgf L D.μ f lam / lam - expect D.μ f ≤ lam * ((Lip * Lip) / (2 * α)) := by grind
  have hmul2 := mul_le_mul_left_of hq (by grind : 0 ≤ lam)
  have hshift : cgf L D.μ (fun i => f i - expect D.μ f) lam =
      cgf L D.μ f lam - lam * expect D.μ f := by
    unfold cgf mgf
    have hfactor : expect D.μ (fun i => L.exp (lam * (f i - expect D.μ f))) =
        L.exp (-(lam * expect D.μ f)) * expect D.μ (fun i => L.exp (lam * f i)) := by
      rw [← expect_mul_left]
      apply expect_congr D.μ; intro i _
      have heq : lam * (f i - expect D.μ f) = -(lam * expect D.μ f) + lam * f i := by grind
      rw [heq, L.exp_add]
    rw [hfactor, L.log_mul (L.exp_pos _) (expect_pos D.μ hn (fun i _ => L.exp_pos _)), L.log_exp]
    grind
  rw [hshift]
  have hlamne : lam ≠ 0 := by grind
  have hαne : α ≠ 0 := by have := hLSI.1; grind
  grind

/-- Headline 39: Exponential Markov inequality for finite probability measures:
for any `λ > 0` and threshold `r`, `P_μ(f - E_μ[f] ≥ r) ≤ exp(ψ_{f - E f}(λ) - λ r)`. -/
theorem markov_exp_tail (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) {lam : R} (hlam : 0 < lam) (r : R) :
    probEvent μ (fun i => r ≤ f i - expect μ f) ≤
      L.exp (cgf L μ (fun i => f i - expect μ f) lam - lam * r) := by
  let g : Nat → R := fun i => f i - expect μ f
  have hpt : ∀ i, i < n → (if r ≤ g i then (1 : R) else 0) ≤ L.exp (lam * (g i - r)) := by
    intro i _
    by_cases h : r ≤ g i
    · simp [h]
      have hge0 : 0 ≤ lam * (g i - r) := mul_nonneg_of (by grind) (by grind)
      have := exp_mono L hge0
      rwa [exp_zero L] at this
    · simp [h]
      have := L.exp_pos (lam * (g i - r)); grind
  have havg := expect_mono μ hpt
  have hrhs : expect μ (fun i => L.exp (lam * (g i - r))) =
      L.exp (cgf L μ g lam - lam * r) := by
    have h1 : expect μ (fun i => L.exp (lam * (g i - r))) =
        L.exp (-(lam * r)) * mgf L μ g lam := by
      unfold mgf
      rw [← expect_mul_left]
      apply expect_congr μ; intro i _
      have heq : lam * (g i - r) = -(lam * r) + lam * g i := by grind
      rw [heq, L.exp_add]
    rw [h1]
    unfold cgf
    have hpos := mgf_pos L hn μ g lam
    rw [exp_sub L, L.exp_log hpos, exp_neg L]
    grind
  unfold probEvent
  rw [← hrhs]
  exact havg

/-- Headline 40: Exact discrete Chernoff sub-Gaussian tail:
from `ψ_{f - E f}(λ) ≤ λ^2 L^2 / (4 α)` evaluated at the optimal `λ* = 2 α r / L^2`,
`P_μ(f - E_μ[f] ≥ r) ≤ exp(-α r^2 / L^2)`. -/
theorem chernoff_subgaussian_tail_discrete (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) {α Lip r : R}
    (hα : 0 < α) (hLip : 0 < Lip) (hr : 0 < r)
    (hmgf : ∀ lam : R, 0 < lam →
      cgf L μ (fun i => f i - expect μ f) lam ≤ (lam * lam * (Lip * Lip)) / (4 * α)) :
    probEvent μ (fun i => r ≤ f i - expect μ f) ≤ L.exp (-(α * (r * r)) / (Lip * Lip)) := by
  let lamStar : R := (2 * α * r) / (Lip * Lip)
  have hLip2 : 0 < Lip * Lip := mul_pos_of hLip hLip
  have hlamStar : 0 < lamStar := div_pos_of (mul_pos_of (mul_pos_of (by grind) hα) hr) hLip2
  have hmk := markov_exp_tail L hn μ f hlamStar r
  have hbd := hmgf lamStar hlamStar
  have hexp_eval : (lamStar * lamStar * (Lip * Lip)) / (4 * α) - lamStar * r =
      -(α * (r * r)) / (Lip * Lip) := by
    have hαne : α ≠ 0 := by grind
    have hLne : Lip ≠ 0 := by grind
    change (((2 * α * r) / (Lip * Lip)) * ((2 * α * r) / (Lip * Lip)) * (Lip * Lip)) / (4 * α) -
      ((2 * α * r) / (Lip * Lip)) * r = -(α * (r * r)) / (Lip * Lip)
    grind
  have hmono := exp_mono L (by grind :
    cgf L μ (fun i => f i - expect μ f) lamStar - lamStar * r ≤ -(α * (r * r)) / (Lip * Lip))
  grind

/-- Headline 41: Exact continuum Chernoff sub-Gaussian tail:
from `ψ_{f - E f}(λ) ≤ λ^2 L^2 / (2 α)` evaluated at the optimal `λ* = α r / L^2`,
`P_μ(f - E_μ[f] ≥ r) ≤ exp(-α r^2 / (2 L^2))` (sharp for `N(0,1)` with `α = 1, L = 1`). -/
theorem chernoff_subgaussian_tail_continuum (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) {α Lip r : R}
    (hα : 0 < α) (hLip : 0 < Lip) (hr : 0 < r)
    (hmgf : ∀ lam : R, 0 < lam →
      cgf L μ (fun i => f i - expect μ f) lam ≤ (lam * lam * (Lip * Lip)) / (2 * α)) :
    probEvent μ (fun i => r ≤ f i - expect μ f) ≤ L.exp (-(α * (r * r)) / (2 * (Lip * Lip))) := by
  let lamStar : R := (α * r) / (Lip * Lip)
  have hLip2 : 0 < Lip * Lip := mul_pos_of hLip hLip
  have hlamStar : 0 < lamStar := div_pos_of (mul_pos_of hα hr) hLip2
  have hmk := markov_exp_tail L hn μ f hlamStar r
  have hbd := hmgf lamStar hlamStar
  have hexp_eval : (lamStar * lamStar * (Lip * Lip)) / (2 * α) - lamStar * r =
      -(α * (r * r)) / (2 * (Lip * Lip)) := by
    have hαne : α ≠ 0 := by grind
    have hLne : Lip ≠ 0 := by grind
    change (((α * r) / (Lip * Lip)) * ((α * r) / (Lip * Lip)) * (Lip * Lip)) / (2 * α) -
      ((α * r) / (Lip * Lip)) * r = -(α * (r * r)) / (2 * (Lip * Lip))
    grind
  have hmono := exp_mono L (by grind :
    cgf L μ (fun i => f i - expect μ f) lamStar - lamStar * r ≤ -(α * (r * r)) / (2 * (Lip * Lip)))
  grind

/-- Headline 42: Two-sided discrete sub-Gaussian concentration tail:
`P_μ(f - E f ≥ r ∨ E f - f ≥ r) ≤ 2 exp(-α r^2 / L^2)`. -/
theorem chernoff_two_sided_subgaussian (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (f : Nat → R) {α Lip r : R}
    (hα : 0 < α) (hLip : 0 < Lip) (hr : 0 < r)
    (hpos : ∀ lam : R, 0 < lam →
      cgf L μ (fun i => f i - expect μ f) lam ≤ (lam * lam * (Lip * Lip)) / (4 * α))
    (hneg : ∀ lam : R, 0 < lam →
      cgf L μ (fun i => (-f i) - expect μ (fun j => -f j)) lam ≤ (lam * lam * (Lip * Lip)) / (4 * α)) :
    probEvent μ (fun i => r ≤ f i - expect μ f ∨ r ≤ expect μ f - f i) ≤
      2 * L.exp (-(α * (r * r)) / (Lip * Lip)) := by
  have hup := chernoff_subgaussian_tail_discrete L hn μ f hα hLip hr hpos
  have hdn_raw := chernoff_subgaussian_tail_discrete L hn μ (fun i => -f i) hα hLip hr hneg
  have hmean_neg : expect μ (fun j => -f j) = -expect μ f := by
    have hc : expect μ (fun j => -f j) = expect μ (fun j => (-1 : R) * f j) :=
      expect_congr μ (fun j _ => by grind)
    rw [hc, expect_mul_left]; grind
  have hdn : probEvent μ (fun i => r ≤ expect μ f - f i) ≤ L.exp (-(α * (r * r)) / (Lip * Lip)) := by
    have heq : probEvent μ (fun i => r ≤ expect μ f - f i) =
        probEvent μ (fun i => r ≤ (-f i) - expect μ (fun j => -f j)) := by
      unfold probEvent
      apply expect_congr μ; intro i _
      rw [hmean_neg]
      have hiff : (r ≤ expect μ f - f i) ↔ (r ≤ -f i - -expect μ f) := by grind
      by_cases h : r ≤ expect μ f - f i
      · simp [h, hiff.mp h]
      · have hneg_p : ¬ (r ≤ -f i - -expect μ f) := fun h' => h (hiff.mpr h')
        simp [h, hneg_p]
    rw [heq]; exact hdn_raw
  have hunion := probEvent_union_le μ (fun i => r ≤ f i - expect μ f) (fun i => r ≤ expect μ f - f i)
  grind

/-- Headline 43: Poincaré-only Bobkov–Ledoux 1-step MGF recurrence:
under Poincaré gap `λ_gap > 0` and edge-`L`-Lipschitz `f`, for `θ = λ^2 L^2 / (8 λ_gap) < 1`,
`Z(λ) ≤ (1 / (1 - θ)) * Z(λ / 2)^2`. -/
theorem poincare_bobkov_ledoux_step (L : LogExpModel R) {n : Nat}
    (C : RevChain R n) {gap : R} (hgap : 0 < gap)
    (hPoinc : ∀ h : Nat → R, gap * variance C.μ h ≤ chainDirichlet C h)
    {f : Nat → R} {Lip : R} (hf : EdgeLipschitz C f Lip)
    (lam : R) (hth : (lam * lam * (Lip * Lip)) / (8 * gap) < 1) :
    mgf L C.μ f lam ≤
      (1 / (1 - (lam * lam * (Lip * Lip)) / (8 * gap))) *
      (mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2)) := by
  let h : Nat → R := fun i => L.exp ((lam / 2) * f i)
  have hvar : variance C.μ h = mgf L C.μ f lam - mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2) := by
    rw [variance_eq_expect_sq_sub]
    have hsq : expect C.μ (fun i => h i * h i) = mgf L C.μ f lam := by
      unfold mgf
      apply expect_congr C.μ; intro i _
      change L.exp ((lam / 2) * f i) * L.exp ((lam / 2) * f i) = L.exp (lam * f i)
      rw [← L.exp_add]
      have : (lam / 2) * f i + (lam / 2) * f i = lam * f i := by grind
      rw [this]
    rw [hsq]; rfl
  have hp := hPoinc h
  have hd := discrete_dirichlet_exp_lipschitz_bound L C hf lam
  have h1 : gap * (mgf L C.μ f lam - mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2)) ≤
      ((lam * lam * (Lip * Lip)) / 8) * mgf L C.μ f lam := by
    rw [← hvar]; grind
  have hinv := inv_pos_of hgap
  have h2 := mul_le_mul_left_of h1 (by grind : 0 ≤ gap⁻¹)
  have hgapne : gap ≠ 0 := by grind
  have h3 : (1 - (lam * lam * (Lip * Lip)) / (8 * gap)) * mgf L C.μ f lam ≤
      mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2) := by
    have hlhs : gap⁻¹ * (gap * (mgf L C.μ f lam - mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2))) =
        mgf L C.μ f lam - mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2) := by grind
    have hrhs : gap⁻¹ * (((lam * lam * (Lip * Lip)) / 8) * mgf L C.μ f lam) =
        ((lam * lam * (Lip * Lip)) / (8 * gap)) * mgf L C.μ f lam := by grind
    rw [hlhs, hrhs] at h2
    grind
  have hden : 0 < 1 - (lam * lam * (Lip * Lip)) / (8 * gap) := by grind
  have h4 := (le_div_iff_of hden).mpr (by grind : mgf L C.μ f lam * (1 - (lam * lam * (Lip * Lip)) / (8 * gap)) ≤
      mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2))
  grind

/-- Inductive Bobkov–Ledoux product factor `∏_{k=0}^{m-1} (1 - θ / 4^k)^{-(2^k)}`. -/
def blFactor (θ : R) : Nat → R
  | 0 => 1
  | m + 1 => (1 / (1 - θ)) * (blFactor (θ / 4) m * blFactor (θ / 4) m)

/-- Inductive power `x^(2^m)`. -/
def sqPow (x : R) : Nat → R
  | 0 => x
  | m + 1 => sqPow x m * sqPow x m

/-- Dyadic halving `lam / 2^m`. -/
def halfPow (lam : R) : Nat → R
  | 0 => lam
  | m + 1 => halfPow (lam / 2) m

theorem blFactor_nonneg {θ : R} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∀ m : Nat, 0 ≤ blFactor θ m := by
  intro m
  induction m generalizing θ with
  | zero => simp only [blFactor]; grind
  | succ k ih =>
    simp only [blFactor]
    have hq0 : 0 ≤ θ / 4 := div_nonneg_of h0 (by grind)
    have hq1 : θ / 4 < 1 := (div_lt_iff_of (by grind)).mpr (by grind)
    have ihk := ih hq0 hq1
    exact mul_nonneg_of (div_nonneg_of (by grind) (by grind)) (mul_nonneg_of ihk ihk)

/-- Headline 44: m-step iterated Bobkov–Ledoux Poincaré-only MGF product bound:
for any `m ≥ 0` and `θ = λ^2 L^2 / (8 λ_gap) < 1`,
`Z(λ) ≤ blFactor(θ, m) * Z(λ / 2^m)^{2^m}`. -/
theorem poincare_bobkov_ledoux_iterated (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (C : RevChain R n) {gap : R} (hgap : 0 < gap)
    (hPoinc : ∀ h : Nat → R, gap * variance C.μ h ≤ chainDirichlet C h)
    {f : Nat → R} {Lip : R} (hf : EdgeLipschitz C f Lip) :
    ∀ (m : Nat) (lam : R),
      (lam * lam * (Lip * Lip)) / (8 * gap) < 1 →
      mgf L C.μ f lam ≤
        blFactor ((lam * lam * (Lip * Lip)) / (8 * gap)) m *
        sqPow (mgf L C.μ f (halfPow lam m)) m := by
  intro m
  induction m with
  | zero =>
    intro lam _
    simp only [blFactor, sqPow, halfPow]; grind
  | succ k ih =>
    intro lam hth
    have hstep := poincare_bobkov_ledoux_step L C hgap hPoinc hf lam hth
    have hth_half : ((lam / 2) * (lam / 2) * (Lip * Lip)) / (8 * gap) =
        ((lam * lam * (Lip * Lip)) / (8 * gap)) / 4 := by
      have hgapne : gap ≠ 0 := by grind
      grind
    have hth_nn : 0 ≤ (lam * lam * (Lip * Lip)) / (8 * gap) :=
      div_nonneg_of (mul_nonneg_of (sq_nonneg_of lam) (sq_nonneg_of Lip)) (by grind)
    have hth4_lt : ((lam / 2) * (lam / 2) * (Lip * Lip)) / (8 * gap) < 1 := by
      rw [hth_half]
      exact (div_lt_iff_of (by grind)).mpr (by grind)
    have ih_half := ih (lam / 2) hth4_lt
    have hZ_nn : 0 ≤ mgf L C.μ f (lam / 2) := by
      have := mgf_pos L hn C.μ f (lam / 2); grind
    have hsq_le : mgf L C.μ f (lam / 2) * mgf L C.μ f (lam / 2) ≤
        (blFactor (((lam * lam * (Lip * Lip)) / (8 * gap)) / 4) k *
         sqPow (mgf L C.μ f (halfPow (lam / 2) k)) k) *
        (blFactor (((lam * lam * (Lip * Lip)) / (8 * gap)) / 4) k *
         sqPow (mgf L C.μ f (halfPow (lam / 2) k)) k) := by
      rw [← hth_half]
      have hrhs_nn : 0 ≤ blFactor (((lam / 2) * (lam / 2) * (Lip * Lip)) / (8 * gap)) k *
          sqPow (mgf L C.μ f (halfPow (lam / 2) k)) k :=
        Std.IsPreorder.le_trans _ _ _ hZ_nn ih_half
      have h1 := mul_le_mul_right_of ih_half hZ_nn
      have h2 := mul_le_mul_left_of ih_half hrhs_nn
      exact Std.IsPreorder.le_trans _ _ _ h1 h2
    have hinv_nn : 0 ≤ 1 / (1 - (lam * lam * (Lip * Lip)) / (8 * gap)) :=
      div_nonneg_of (by grind) (by grind)
    have hmul := mul_le_mul_left_of hsq_le hinv_nn
    have hcomb := Std.IsPreorder.le_trans _ _ _ hstep hmul
    simp only [blFactor, sqPow, halfPow]
    let A := blFactor (((lam * lam * (Lip * Lip)) / (8 * gap)) / 4) k
    let B := sqPow (mgf L C.μ f (halfPow (lam / 2) k)) k
    let Cfac := 1 / (1 - (lam * lam * (Lip * Lip)) / (8 * gap))
    have hrearr : Cfac * ((A * B) * (A * B)) = (Cfac * (A * A)) * (B * B) := by grind
    change mgf L C.μ f lam ≤ (Cfac * (A * A)) * (B * B)
    rw [← hrearr]
    exact hcomb

end ReversibleChains

end LsiHerbstObstructionsV2
