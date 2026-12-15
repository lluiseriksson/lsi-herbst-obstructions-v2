import PoincareVsLsiSeparation

/-!
# CompactRotorHolleyStroock

Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 3A & Pillar 3B for
`ARR-2026-3TG8KQ8WTF9M4SP7` (Version 2):
1. **Periodic Wilson Rotor & Compact-Gauge Curvature Failure:**
   - Global concavity of `V(θ) = -β cos θ` on the open antipodal semicircle `cos θ < 0`
     (`V''(π) = -β < 0`), refuting global Bakry–Émery `Hess V ≥ κ` for every `κ ≥ 0, β > 0`.
   - Pure `Rat` discrete 4-clock and 6-clock antipodal second-difference obstructions
     (`Δ² V_4(π) = -2β < 0`, `Δ² V_6(π) = -β < 0`).
   - Exact Bakry–Émery breakdown threshold on `SU(N_c)` lattice Yang–Mills combining
     `Ric_{SU(N_c)} = N_c / 4` (under `⟨X, Y⟩ = -2 tr(XY)`) with `k = 2(d - 1)` incident
     plaquettes: `Ric + Hess S_W < 0` for all `β > N_c / (4 k)` (in `d = 4`: `β > N_c / 24`).
   - Exact linear volume growth of the Wilson action oscillation `osc(S_Λ) = 2 β N`.
2. **Exact Holley–Stroock Perturbation & Exponential Volume-Collapse Sharpness:**
   - Variational entropy comparison `Ent_ν(f) ≤ (e^{-m} / Z_V) Ent_μ(f)` for Gibbs tilt `ν ∝ e^{-V} μ`.
   - Exact Holley–Stroock LSI lower bounds: `α_LSI(ν) ≥ α e^{-osc(V)}` (diffusion/gradient form,
     exact `Z_V` cancellation) and `α_LSI(ν) ≥ α e^{-2 osc(V)}` (two-sided conductance perturbation).
   - Unconditional volume collapse of naive global Holley–Stroock below any positive floor `ε > 0`.
   - Exact exponential sharpness witnesses:
     (a) 3-state symmetric double-well barrier chain (`osc V = B`, `α_LSI ≤ λ_gap ≤ (1/2) e^{-B}`),
     (b) 4-state ferromagnetic `ℤ₂` two-spin Ising chain (`osc H = 2β`, `α_LSI ≤ λ_gap ≤ e^{-2β}`).
-/

namespace LsiHerbstObstructionsV2

open Classical

section CompactRotorObstructions

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Headline 60: Global curvature failure of the periodic Wilson potential `V(θ) = -β cos θ`:
at any point with `cos θ < 0` (in particular the antipodal point `cos π = -1`),
`V''(θ) = β cos θ < 0`, refuting global Bakry–Émery `Hess V ≥ κ` for every `κ ≥ 0, β > 0`. -/
theorem wilson_rotor_concave_antipodal {β c κ : R} (hβ : 0 < β) (hc : c < 0) (hκ : 0 ≤ κ) :
    β * c < 0 ∧ ¬ (κ ≤ β * c) := by
  have hneg : 0 < β * (-c) := mul_pos_of hβ (by grind)
  have h1 : β * c < 0 := by grind
  exact ⟨h1, by grind⟩

/-- Exact 4-clock cosine table `c₄(k) ∈ {1, 0, -1, 0}` on `ℤ/4ℤ`. -/
def clock4Cos : Nat → Rat
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | _ => 0

/-- Exact 6-clock cosine table `c₆(k) ∈ {1, 1/2, -1/2, -1, -1/2, 1/2}` on `ℤ/6ℤ`. -/
def clock6Cos : Nat → Rat
  | 0 => 1
  | 1 => 1 / 2
  | 2 => -(1 / 2)
  | 3 => -1
  | 4 => -(1 / 2)
  | _ => 1 / 2

/-- Headline 61: Pure `Rat` 4-clock Wilson antipodal second difference `Δ² V₄(π) = -2β < 0`. -/
theorem wilson_clock4_second_diff_neg {β : Rat} (hβ : 0 < β) :
    let V : Nat → Rat := fun k => -β * clock4Cos k
    V 3 - 2 * V 2 + V 1 = -2 * β ∧ V 3 - 2 * V 2 + V 1 < 0 := by
  intro V
  have heq : V 3 - 2 * V 2 + V 1 = -2 * β := by
    simp only [V, clock4Cos]; grind
  exact ⟨heq, by grind⟩

/-- Headline 62: Pure `Rat` 6-clock Wilson antipodal second difference `Δ² V₆(π) = -β < 0`. -/
theorem wilson_clock6_second_diff_neg {β : Rat} (hβ : 0 < β) :
    let V : Nat → Rat := fun k => -β * clock6Cos k
    V 4 - 2 * V 3 + V 2 = -β ∧ V 4 - 2 * V 3 + V 2 < 0 := by
  intro V
  have heq : V 4 - 2 * V 3 + V 2 = -β := by
    simp only [V, clock6Cos]; grind
  exact ⟨heq, by grind⟩

/-- Headline 63: Pure `Rat` `SU(N_c)` Bakry–Émery weak-coupling breakdown threshold:
combining `Ric_{SU(N_c)} = N_c / 4` (metric `⟨X, Y⟩ = -2 tr(XY)`) with `k` incident plaquettes
per link, `Ric + Hess S_W = N_c / 4 - k β < 0` whenever `β > N_c / (4 k)`.
In `d = 4` (`k = 6`), Bakry–Émery positivity fails for all `β > 1/12` (`SU(2)`) and `β > 1/8` (`SU(3)`). -/
theorem wilson_suNc_bakry_emery_failure_threshold {Nc k : Nat} (hk : 0 < k) {β : Rat}
    (hβ : (Nc : Rat) / (4 * (k : Rat)) < β) :
    (Nc : Rat) / 4 - (k : Rat) * β < 0 := by
  have hk_pos : (0 : Rat) < (k : Rat) := by
    have : (natR k : Rat) = (k : Rat) := natR_rat k
    rw [← this]; exact natR_pos hk
  have h4k : (0 : Rat) < 4 * (k : Rat) := by grind
  have h1 := (div_lt_iff_of h4k).mp hβ
  grind

/-- Headline 64: Exact linear volume growth of the N-plaquette Wilson action oscillation:
for `S_Λ(c) = -β ∑_{p < N} c_p` with `c_p ∈ [-1, 1]`,
`S_Λ(c) ∈ [-β N, +β N]` with exact oscillation `2 β N` attained between `c ≡ +1` and `c ≡ -1`. -/
theorem wilson_volume_oscillation_linear {β : R} (hβ : 0 < β) (N : Nat) (c : Nat → R)
    (hc : ∀ p, p < N → -1 ≤ c p ∧ c p ≤ 1) :
    -(β * natR N) ≤ fsum (fun p => -β * c p) N ∧
    fsum (fun p => -β * c p) N ≤ β * natR N ∧
    fsum (fun _ => -β * (-1 : R)) N - fsum (fun _ => -β * (1 : R)) N = 2 * β * natR N := by
  have hlo : -(β * natR N) ≤ fsum (fun p => -β * c p) N := by
    have hpt : ∀ p, p < N → -β ≤ -β * c p := by
      intro p hp
      have h1 := mul_le_mul_left_of (hc p hp).2 (by grind : 0 ≤ β)
      grind
    have hsum := fsum_mono hpt
    rw [fsum_const] at hsum; grind
  have hhi : fsum (fun p => -β * c p) N ≤ β * natR N := by
    have hpt : ∀ p, p < N → -β * c p ≤ β := by
      intro p hp
      have h1 := mul_le_mul_left_of (hc p hp).1 (by grind : 0 ≤ β)
      grind
    have hsum := fsum_mono hpt
    rw [fsum_const] at hsum; grind
  have hosc : fsum (fun _ => -β * (-1 : R)) N - fsum (fun _ => -β * (1 : R)) N = 2 * β * natR N := by
    rw [fsum_const, fsum_const]; grind
  exact ⟨hlo, hhi, hosc⟩

end CompactRotorObstructions

section HolleyStroockPerturbation

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Gibbs-perturbed probability measure `ν_i = μ_i exp(-V_i) / Z_V`. -/
def gibbsPerturb (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (V : Nat → R) : ProbMeasure R n where
  w := fun i => (μ.w i * L.exp (-V i)) / expect μ (fun j => L.exp (-V j))
  pos := fun i hi => div_pos_of (mul_pos_of (μ.pos i hi) (L.exp_pos _))
    (expect_pos μ hn (fun j _ => L.exp_pos _))
  sum_one := by
    let Z := expect μ (fun j => L.exp (-V j))
    have hZpos : 0 < Z := expect_pos μ hn (fun j _ => L.exp_pos _)
    have hZne : Z ≠ 0 := by grind
    have hc : fsum (fun i => (μ.w i * L.exp (-V i)) / Z) n =
        fsum (fun i => (μ.w i * L.exp (-V i)) * Z⁻¹) n :=
      fsum_congr (fun i _ => by grind)
    rw [hc, fsum_mul_right]
    change Z * Z⁻¹ = 1
    grind

/-- Headline 65: Variational Holley–Stroock entropy comparison:
if `m ≤ V_i` for all `i < n`, then for every `f ≥ 0` with `E_μ[f] > 0`,
`Ent_ν(f) ≤ (exp(-m) / Z_V) * Ent_μ(f)`. -/
theorem holley_stroock_entropy_comparison (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (μ : ProbMeasure R n) (V : Nat → R) {m : R} (hm : ∀ i, i < n → m ≤ V i)
    {f : Nat → R} (hf : ∀ i, i < n → 0 ≤ f i) (hEf_μ : 0 < expect μ f)
    (hEf_ν : 0 < expect (gibbsPerturb L hn μ V) f) :
    entropy L (gibbsPerturb L hn μ V) f ≤
      (L.exp (-m) / expect μ (fun j => L.exp (-V j))) * entropy L μ f := by
  let ν := gibbsPerturb L hn μ V
  let Z := expect μ (fun j => L.exp (-V j))
  have hZpos : 0 < Z := expect_pos μ hn (fun j _ => L.exp_pos _)
  let c := expect μ f
  have hshift := entropy_shift_variational L ν hEf_ν hEf_μ
  -- Pointwise: φ_c(f_i) ≥ 0 and ν_i = μ_i exp(-V_i)/Z ≤ (exp(-m)/Z) * μ_i
  have hpt : ∀ i, i < n →
      ν.w i * (entTerm L (f i) - f i * L.log c - f i + c) ≤
      (L.exp (-m) / Z) * (μ.w i * (entTerm L (f i) - f i * L.log c - f i + c)) := by
    intro i hi
    have hφ_nn := entTerm_bregman_nonneg L (hf i hi) hEf_μ
    have hexp_le : L.exp (-V i) ≤ L.exp (-m) := exp_mono L (by have := hm i hi; grind)
    have hμ_pos := μ.pos i hi
    have hnum_le := mul_le_mul_left_of hexp_le (by grind : 0 ≤ μ.w i)
    have hdiv_le := div_le_div_right_of hnum_le hZpos
    have hmul := mul_le_mul_right_of hdiv_le hφ_nn
    change ((μ.w i * L.exp (-V i)) / Z) * (entTerm L (f i) - f i * L.log c - f i + c) ≤ _
    have hrhs : (μ.w i * L.exp (-m)) / Z * (entTerm L (f i) - f i * L.log c - f i + c) =
        (L.exp (-m) / Z) * (μ.w i * (entTerm L (f i) - f i * L.log c - f i + c)) := by grind
    rw [hrhs] at hmul; exact hmul
  have hsum := fsum_mono hpt
  rw [fsum_mul_left] at hsum
  have hμ_ent : fsum (fun i => μ.w i * (entTerm L (f i) - f i * L.log c - f i + c)) n =
      entropy L μ f := by
    change expect μ (fun i => entTerm L (f i) - f i * L.log c - f i + c) = entropy L μ f
    have h0 : expect μ (fun i => entTerm L (f i) - f i * L.log c - f i + c) =
        expect μ (fun i => (entTerm L (f i) - (L.log c) * f i - f i) + c) :=
      expect_congr μ (fun i _ => by grind)
    rw [h0, expect_add, expect_sub, expect_sub, expect_mul_left, expect_const]
    unfold entropy; change _ = _; grind
  rw [hμ_ent] at hsum
  exact Std.IsPreorder.le_trans _ _ _ hshift hsum

/-- Headline 66: Exact Holley–Stroock LSI Perturbation Theorem (diffusion/local-gradient form):
if `D` has LSI(`α`), `m ≤ V_i ≤ M`, and `E_ν(h) ≥ (exp(-M) / Z_V) E_μ(h)` (exact for any
local carré-du-champ `E_ν(h) = E_ν[Γ(h)]`), then `ν` satisfies LSI(`α * exp(-(M - m))`)
with exact cancellation of `Z_V`! -/
theorem holley_stroock_lsi_diffusion (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (D : DirichletSpace R n) (V : Nat → R) {m M α : R}
    (hm : ∀ i, i < n → m ≤ V i)
    (hLSI : SatisfiesLSI L D α)
    (E_ν : (Nat → R) → R)
    (hE_cmp : ∀ h : Nat → R,
      (L.exp (-M) / expect D.μ (fun j => L.exp (-V j))) * D.E h ≤ E_ν h)
    (h : Nat → R) (hh : ∀ i, i < n → 0 < h i) :
    entropy L (gibbsPerturb L hn D.μ V) (fun i => h i * h i) ≤
      (2 / (α * L.exp (-(M - m)))) * E_ν h := by
  let ν := gibbsPerturb L hn D.μ V
  let Z := expect D.μ (fun j => L.exp (-V j))
  have hZpos : 0 < Z := expect_pos D.μ hn (fun j _ => L.exp_pos _)
  have hsq_pos : ∀ i, i < n → 0 < h i * h i := fun i hi => mul_pos_of (hh i hi) (hh i hi)
  have hEf_μ : 0 < expect D.μ (fun i => h i * h i) := expect_pos D.μ hn hsq_pos
  have hEf_ν : 0 < expect ν (fun i => h i * h i) := expect_pos ν hn hsq_pos
  have hEnt_cmp := holley_stroock_entropy_comparison L hn D.μ V hm
    (fun i hi => by have := hsq_pos i hi; grind) hEf_μ hEf_ν
  have h1 := hLSI.2 h hh
  have hfac_nn : 0 ≤ L.exp (-m) / Z := div_nonneg_of (by have := L.exp_pos (-m); grind) hZpos
  have h2 := mul_le_mul_left_of h1 hfac_nn
  have hα_pos := hLSI.1
  have heM_pos := L.exp_pos (-M)
  have heMm_pos := L.exp_pos (-(M - m))
  have hcoeff_pos : 0 ≤ 2 / (α * L.exp (-(M - m))) := div_nonneg_of (by grind) (mul_pos_of hα_pos heMm_pos)
  have h3 := mul_le_mul_left_of (hE_cmp h) hcoeff_pos
  have hexp_id : L.exp (-M) / L.exp (-(M - m)) = L.exp (-m) := by
    rw [← exp_sub L]
    have harg : -M - -(M - m) = -m := by grind
    rw [harg]
  have hcancel : (L.exp (-m) / Z) * ((2 / α) * D.E h) =
      (2 / (α * L.exp (-(M - m)))) * ((L.exp (-M) / Z) * D.E h) := by
    rw [← hexp_id]
    have hZne : Z ≠ 0 := by grind
    have hαne : α ≠ 0 := by grind
    have hene : L.exp (-(M - m)) ≠ 0 := by grind
    grind
  rw [hcancel] at h2
  exact Std.IsPreorder.le_trans _ _ _ hEnt_cmp (Std.IsPreorder.le_trans _ _ _ h2 h3)

/-- Headline 67: Exact Holley–Stroock LSI Perturbation Theorem (two-sided conductance form):
when jump conductances also deform by at least `exp(-(M - m))`, i.e.
`E_ν(h) ≥ (exp(-M) / Z_V) * exp(-(M - m)) * E_μ(h)`, then `ν` satisfies LSI(`α * exp(-2 (M - m))`). -/
theorem holley_stroock_lsi_conductance (L : LogExpModel R) {n : Nat} (hn : 0 < n)
    (D : DirichletSpace R n) (V : Nat → R) {m M α : R}
    (hm : ∀ i, i < n → m ≤ V i)
    (hLSI : SatisfiesLSI L D α)
    (E_ν : (Nat → R) → R)
    (hE_cmp : ∀ h : Nat → R,
      (L.exp (-M) / expect D.μ (fun j => L.exp (-V j))) * L.exp (-(M - m)) * D.E h ≤ E_ν h)
    (h : Nat → R) (hh : ∀ i, i < n → 0 < h i) :
    entropy L (gibbsPerturb L hn D.μ V) (fun i => h i * h i) ≤
      (2 / (α * L.exp (-(2 * (M - m))))) * E_ν h := by
  let ν := gibbsPerturb L hn D.μ V
  let Z := expect D.μ (fun j => L.exp (-V j))
  have hZpos : 0 < Z := expect_pos D.μ hn (fun j _ => L.exp_pos _)
  have hsq_pos : ∀ i, i < n → 0 < h i * h i := fun i hi => mul_pos_of (hh i hi) (hh i hi)
  have hEf_μ : 0 < expect D.μ (fun i => h i * h i) := expect_pos D.μ hn hsq_pos
  have hEf_ν : 0 < expect ν (fun i => h i * h i) := expect_pos ν hn hsq_pos
  have hEnt_cmp := holley_stroock_entropy_comparison L hn D.μ V hm
    (fun i hi => by have := hsq_pos i hi; grind) hEf_μ hEf_ν
  have h1 := hLSI.2 h hh
  have hfac_nn : 0 ≤ L.exp (-m) / Z := div_nonneg_of (by have := L.exp_pos (-m); grind) hZpos
  have h2 := mul_le_mul_left_of h1 hfac_nn
  have hα_pos := hLSI.1
  have he2_pos := L.exp_pos (-(2 * (M - m)))
  have hcoeff_pos : 0 ≤ 2 / (α * L.exp (-(2 * (M - m)))) := div_nonneg_of (by grind) (mul_pos_of hα_pos he2_pos)
  have h3 := mul_le_mul_left_of (hE_cmp h) hcoeff_pos
  have hexp_id : (L.exp (-M) * L.exp (-(M - m))) / L.exp (-(2 * (M - m))) = L.exp (-m) := by
    rw [← L.exp_add, ← exp_sub L]
    have harg : (-M + -(M - m)) - -(2 * (M - m)) = -m := by grind
    rw [harg]
  have hcancel : (L.exp (-m) / Z) * ((2 / α) * D.E h) =
      (2 / (α * L.exp (-(2 * (M - m))))) * ((L.exp (-M) / Z) * L.exp (-(M - m)) * D.E h) := by
    rw [← hexp_id]
    have hZne : Z ≠ 0 := by grind
    have hαne : α ≠ 0 := by grind
    have hene : L.exp (-(2 * (M - m))) ≠ 0 := by grind
    grind
  rw [hcancel] at h2
  exact Std.IsPreorder.le_trans _ _ _ hEnt_cmp (Std.IsPreorder.le_trans _ _ _ h2 h3)

/-- Headline 68: Unconditional volume collapse of naive volume-wide Holley–Stroock:
for any single-site constant `α₀ > 0`, coupling `β > 0`, and positive target floor `ε > 0`,
there exists a finite volume `N` such that `α₀ * exp(-(2 * β * N)) < ε`. -/
theorem holley_stroock_volume_collapse [ArchField R] (L : LogExpModel R)
    {α₀ β ε : R} (_hα : 0 < α₀) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ N : Nat, α₀ * L.exp (-(2 * β * natR N)) < ε := by
  obtain ⟨N, hN⟩ := ArchField.exists_nat_gt ((α₀ / ε) / (2 * β))
  refine ⟨N, ?_⟩
  have h2β : 0 < 2 * β := by grind
  have h1 := (div_lt_iff_of h2β).mp hN
  have h2 : α₀ / ε < 1 + 2 * β * natR N := by grind
  have h3 := one_add_le_exp L (2 * β * natR N)
  have hlt_exp : α₀ / ε < L.exp (2 * β * natR N) := by grind
  have h4 := (div_lt_iff_of hε).mp hlt_exp
  have hepos := L.exp_pos (2 * β * natR N)
  have hmul := mul_lt_mul_right_of h4 (inv_pos_of hepos)
  rw [exp_neg L]
  have hene : L.exp (2 * β * natR N) ≠ 0 := by grind
  grind

/-- Symmetric 3-state double-well measure on `{0, 1, 2}` (`{-1, 0, +1}`) with barrier `B ≥ 0`:
`ν_B(0) = ν_B(2) = 1 / (2 + e^{-B})`, `ν_B(1) = e^{-B} / (2 + e^{-B})`. -/
def doubleWellMeasure (L : LogExpModel R) (B : R) : ProbMeasure R 3 where
  w := fun i =>
    if i = 1 then L.exp (-B) / (2 + L.exp (-B))
    else 1 / (2 + L.exp (-B))
  pos := fun i _ => by
    have he := L.exp_pos (-B)
    have hden : 0 < 2 + L.exp (-B) := by grind
    by_cases h1 : i = 1 <;> simp [h1]
    · exact div_pos_of he hden
    · exact div_pos_of (by grind) hden
  sum_one := by
    have he := L.exp_pos (-B)
    have hdenne : 2 + L.exp (-B) ≠ 0 := by grind
    simp only [fsum, Nat.zero_ne_one, ↓reduceIte, show (2 : Nat) ≠ 1 by omega]
    grind

/-- Headline 69: Symmetric 3-state double-well Metropolis chain `doubleWellChain L B` (`B ≥ 0`)
with exact detailed balance (`osc V = B`). -/
def doubleWellChain (L : LogExpModel R) {B : R} (hB : 0 ≤ B) : RevChain R 3 where
  μ := doubleWellMeasure L B
  P := fun i j =>
    if i = 0 then
      if j = 0 then 1 - L.exp (-B) / 2 else if j = 1 then L.exp (-B) / 2 else 0
    else if i = 1 then
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0
    else
      if j = 1 then L.exp (-B) / 2 else if j = 2 then 1 - L.exp (-B) / 2 else 0
  P_nonneg := fun i _ j _ => by
    have he_pos := L.exp_pos (-B)
    have he_le1 : L.exp (-B) ≤ 1 := by
      have h1 := exp_mono L (by grind : -B ≤ 0)
      rwa [exp_zero L] at h1
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> simp [hj0, hj1] <;> grind
    · by_cases hi1 : i = 1
      · simp only [hi1, ↓reduceIte]
        by_cases hj0 : j = 0 <;> by_cases hj2 : j = 2 <;> simp [hj0, hj2] <;> grind
      · simp only [hi0, hi1, ↓reduceIte]
        by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;> simp [hj1, hj2] <;> grind
  row_sum_one := fun i _ => by
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, fsum, show (2 : Nat) ≠ 0 by omega,
        show (2 : Nat) ≠ 1 by omega]
      grind
    · by_cases hi1 : i = 1
      · simp only [hi1, ↓reduceIte, fsum, Nat.one_ne_zero, show (1 : Nat) ≠ 2 by omega,
          show (2 : Nat) ≠ 0 by omega]
        grind
      · simp only [hi0, hi1, ↓reduceIte, fsum, Nat.zero_ne_one, show (0 : Nat) ≠ 2 by omega,
          show (2 : Nat) ≠ 1 by omega]
        grind
  detailed_balance := fun i hi j hj => by
    unfold doubleWellMeasure; dsimp only
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
      simp [Nat.zero_ne_one] <;> grind

/-- Headline 70: Exact exponential Poincaré gap collapse of the symmetric double well:
with `g = (-1, 0, 1)`, `E(g) = (1/2) e^{-B} Var(g)`, so every Poincaré gap satisfies `λ_gap ≤ (1/2) e^{-B}`. -/
theorem double_well_poincare_collapse (L : LogExpModel R) {B : R} (hB : 0 ≤ B) :
    let g : Nat → R := fun i => if i = 0 then -1 else if i = 1 then 0 else 1
    expect (doubleWellMeasure L B) g = 0 ∧
    variance (doubleWellMeasure L B) g = 2 / (2 + L.exp (-B)) ∧
    chainDirichlet (doubleWellChain L hB) g = L.exp (-B) / (2 + L.exp (-B)) ∧
    chainDirichlet (doubleWellChain L hB) g = (L.exp (-B) / 2) * variance (doubleWellMeasure L B) g := by
  intro g
  have he_pos := L.exp_pos (-B)
  have hdenne : 2 + L.exp (-B) ≠ 0 := by grind
  have hmean : expect (doubleWellMeasure L B) g = 0 := by
    unfold expect doubleWellMeasure; dsimp only
    simp only [g, fsum, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
    grind
  have hvar : variance (doubleWellMeasure L B) g = 2 / (2 + L.exp (-B)) := by
    rw [variance_eq_expect_sq_sub, hmean]
    unfold expect doubleWellMeasure; dsimp only
    simp only [g, fsum, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
    grind
  have hdir : chainDirichlet (doubleWellChain L hB) g = L.exp (-B) / (2 + L.exp (-B)) := by
    unfold chainDirichlet doubleWellChain doubleWellMeasure; dsimp only
    simp only [g, fsum, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero,
      show (0 : Nat) ≠ 2 by omega, show (1 : Nat) ≠ 2 by omega,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
    grind
  exact ⟨hmean, hvar, hdir, by rw [hvar, hdir]; grind⟩

/-- Headline 71: Exact exponential sharpness of Holley–Stroock on the double-well barrier model:
every valid LSI constant `α` of `doubleWellChain L B` (`osc V = B ≥ 0`) satisfies
`α ≤ (1 / 2) * exp(-B)`, matching Holley–Stroock's exponential decay `e^{-osc(V)}`! -/
theorem double_well_lsi_exponential_sharpness [ArchField R] (L : LogExpModel R)
    {B α : R} (hB : 0 ≤ B)
    (hLSI : SatisfiesLSI L (doubleWellChain L hB).toDirichletSpace α) :
    α ≤ L.exp (-B) / 2 := by
  let g : Nat → R := fun i => if i = 0 then -1 else if i = 1 then 0 else 1
  have ⟨hmean, hvar, hdir, hratio⟩ := double_well_poincare_collapse L hB
  have hpoinc := lsi_implies_poincare L (doubleWellChain L hB).toDirichletSpace hLSI
    (chainDirichlet_quad (doubleWellChain L hB)) g hmean (1 : R) (by grind)
    (fun i _ => by by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [g, h0, h1] <;> grind)
  change α * variance (doubleWellMeasure L B) g ≤ chainDirichlet (doubleWellChain L hB) g at hpoinc
  rw [hratio] at hpoinc
  have hvar_pos : 0 < variance (doubleWellMeasure L B) g := by
    rw [hvar]; exact div_pos_of (by grind) (by have := L.exp_pos (-B); grind)
  have hinv := inv_pos_of hvar_pos
  have hmul := mul_le_mul_right_of hpoinc (by grind : 0 ≤ (variance (doubleWellMeasure L B) g)⁻¹)
  have hvne : variance (doubleWellMeasure L B) g ≠ 0 := by grind
  grind

/-- 4-state ferromagnetic `ℤ₂` two-spin Ising measure on `{0=(+,+), 1=(+,-), 2=(-,+), 3=(-,-)}`
with Hamiltonian `H(σ₁, σ₂) = -β σ₁ σ₂` (`osc H = 2β`, `β ≥ 0`). -/
def ising2Measure (L : LogExpModel R) (β : R) : ProbMeasure R 4 where
  w := fun i =>
    if i = 0 ∨ i = 3 then 1 / (2 * (1 + L.exp (-(2 * β))))
    else L.exp (-(2 * β)) / (2 * (1 + L.exp (-(2 * β))))
  pos := fun i _ => by
    have he := L.exp_pos (-(2 * β))
    have hden : 0 < 2 * (1 + L.exp (-(2 * β))) := by grind
    by_cases h : i = 0 ∨ i = 3 <;> simp [h]
    · exact div_pos_of (by grind) hden
    · exact div_pos_of he hden
  sum_one := by
    have he := L.exp_pos (-(2 * β))
    have hdenne : 2 * (1 + L.exp (-(2 * β))) ≠ 0 := by grind
    simp only [fsum, ↓reduceIte, Nat.one_ne_zero, show (1 : Nat) ≠ 3 by omega,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 3 by omega, true_or, or_true, or_self]
    grind

/-- Single-spin-flip Metropolis chain on the 4-state ferromagnetic `ℤ₂` two-spin Ising model. -/
def ising2Chain (L : LogExpModel R) {β : R} (hβ : 0 ≤ β) : RevChain R 4 where
  μ := ising2Measure L β
  P := fun i j =>
    let q := L.exp (-(2 * β))
    if i = 0 then
      if j = 0 then 1 - q else if j = 1 ∨ j = 2 then q / 2 else 0
    else if i = 1 then
      if j = 0 ∨ j = 3 then 1 / 2 else 0
    else if i = 2 then
      if j = 0 ∨ j = 3 then 1 / 2 else 0
    else
      if j = 3 then 1 - q else if j = 1 ∨ j = 2 then q / 2 else 0
  P_nonneg := fun i hi j hj => by
    have he_pos := L.exp_pos (-(2 * β))
    have he_le1 : L.exp (-(2 * β)) ≤ 1 := by
      have h1 := exp_mono L (by grind : -(2 * β) ≤ 0)
      rwa [exp_zero L] at h1
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      simp <;> grind
  row_sum_one := fun i hi => by
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> simp [fsum] <;> grind
  detailed_balance := fun i hi j hj => by
    unfold ising2Measure; dsimp only
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      simp <;> grind

/-- Headline 72: Exact exponential LSI & spectral-gap collapse of the ferromagnetic `ℤ₂` two-spin
Ising barrier model (`osc H = 2β ≥ 0`): testing the magnetization `M = (+2, 0, 0, -2)` proves
`E(M) = exp(-2β) * Var(M)` and therefore EVERY valid LSI constant satisfies `α ≤ exp(-2β)`! -/
theorem z2_two_spin_ising_barrier_collapse [ArchField R] (L : LogExpModel R)
    {β α : R} (hβ : 0 ≤ β)
    (hLSI : SatisfiesLSI L (ising2Chain L hβ).toDirichletSpace α) :
    α ≤ L.exp (-(2 * β)) := by
  let M : Nat → R := fun i => if i = 0 then 2 else if i = 3 then -2 else 0
  have he_pos := L.exp_pos (-(2 * β))
  have hdenne : 2 * (1 + L.exp (-(2 * β))) ≠ 0 := by grind
  have hmean : expect (ising2Measure L β) M = 0 := by
    unfold expect ising2Measure; dsimp only
    simp [M, fsum]; grind
  have hvar : variance (ising2Measure L β) M = 4 / (1 + L.exp (-(2 * β))) := by
    rw [variance_eq_expect_sq_sub, hmean]
    unfold expect ising2Measure; dsimp only
    simp [M, fsum]; grind
  have hdir : chainDirichlet (ising2Chain L hβ) M = (4 * L.exp (-(2 * β))) / (1 + L.exp (-(2 * β))) := by
    unfold chainDirichlet ising2Chain ising2Measure; dsimp only
    simp [M, fsum]; grind
  have hpoinc := lsi_implies_poincare L (ising2Chain L hβ).toDirichletSpace hLSI
    (chainDirichlet_quad (ising2Chain L hβ)) M hmean (2 : R) (by grind)
    (fun i hi => by
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi4 with rfl | rfl | rfl | rfl <;> simp [M] <;> grind)
  change α * variance (ising2Measure L β) M ≤ chainDirichlet (ising2Chain L hβ) M at hpoinc
  rw [hvar, hdir] at hpoinc
  have hvar_pos : 0 < 4 / (1 + L.exp (-(2 * β))) := div_pos_of (by grind) (by grind)
  have hmul := mul_le_mul_right_of hpoinc (by have := inv_pos_of hvar_pos; grind : 0 ≤ (4 / (1 + L.exp (-(2 * β))))⁻¹)
  have h1ene : 1 + L.exp (-(2 * β)) ≠ 0 := by grind
  grind

/-- Headline 73 (72nd pure theorem): Extensive barrier collapse on double-well / `ℤ₂` models:
for any coupling `β > 0`, barrier slope `c > 0`, and positive uniform target `α_* > 0`,
there exists finite volume `N` such that every LSI constant `α` of `doubleWellChain L (c * β * N)`
satisfies `α < α_*`. -/
theorem double_well_extensive_barrier_collapse [ArchField R] (L : LogExpModel R)
    {c β αStar : R} (hc : 0 < c) (hβ : 0 < β) (hαStar : 0 < αStar) :
    ∃ N : Nat, ∀ α : R,
      SatisfiesLSI L (doubleWellChain L (B := c * β * natR N)
        (mul_nonneg_of (mul_nonneg_of (by grind) (by grind)) (natR_nonneg N))).toDirichletSpace α →
      α < αStar := by
  obtain ⟨N, hN⟩ := ArchField.exists_nat_gt ((1 / (2 * αStar)) / (c * β))
  refine ⟨N, fun α hLSI => ?_⟩
  have hB : 0 ≤ c * β * natR N := mul_nonneg_of (mul_nonneg_of (by grind) (by grind)) (natR_nonneg N)
  have hup := double_well_lsi_exponential_sharpness L hB hLSI
  have hcβ : 0 < c * β := mul_pos_of hc hβ
  have h1 := (div_lt_iff_of hcβ).mp hN
  have h2 : 1 / (2 * αStar) < 1 + c * β * natR N := by grind
  have h3 := one_add_le_exp L (c * β * natR N)
  have hlt : 1 / (2 * αStar) < L.exp (c * β * natR N) := by grind
  have h2α : 0 < 2 * αStar := by grind
  have h4 := (div_lt_iff_of h2α).mp hlt
  have hepos := L.exp_pos (c * β * natR N)
  have hmul := mul_lt_mul_right_of h4 (inv_pos_of hepos)
  rw [exp_neg L] at hup
  have hene : L.exp (c * β * natR N) ≠ 0 := by grind
  have hlt2 : (L.exp (c * β * natR N))⁻¹ < 2 * αStar := by
    have hrhs : L.exp (c * β * natR N) * (2 * αStar) * (L.exp (c * β * natR N))⁻¹ = 2 * αStar := by grind
    rw [hrhs] at hmul; grind
  have h5 : (L.exp (c * β * natR N))⁻¹ / 2 < αStar := (div_lt_iff_of (by grind)).mpr (by grind)
  grind

end HolleyStroockPerturbation

end LsiHerbstObstructionsV2
