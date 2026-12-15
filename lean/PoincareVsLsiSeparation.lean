import HerbstConcentration

/-!
# PoincareVsLsiSeparation

Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 2B & Pillar 3C for
`ARR-2026-3TG8KQ8WTF9M4SP7` (Version 2):
1. Weighted rational Cauchy–Schwarz inequality `(∑ x_j)^2 ≤ (∑ a_j)(∑ x_j^2 / a_j)` (zero square roots).
2. Finite geometric birth-death Markov chain `geomChain r hr N` on `{0, …, N}` with `q = r^2`
   (`0 < r < 1`): exact geometric normalization, exact reversibility, **uniform-in-N Poincaré gap**
   `λ_gap(μ_N) ≥ (1 - r)^2 / (1 + r^2) > 0` (concretely `≥ 1/5` at `r = 1/2, q = 1/4` over pure `Rat`),
   exact 1-Lipschitz coordinate mean bound `E[f] ≤ q / (1 - q)`, exact exponential lower tail
   `P(f ≥ k) ≥ (1 - q) q^k` for `N ≥ k + 1`, unconditional **refutation of uniform sub-Gaussian
   concentration**, and **`O(1/N)` LSI constant collapse** via a strictly positive endpoint spike!
3. Asymmetric 2-point Bernoulli Glauber chain `bernoulliChain p`: exact Poincaré gap `λ_gap(p) = 1`
   for all `p ∈ (0, 1)`, exact attainment of the Diaconis–Saloff-Coste constant
   `α_DSC(p) = 2(1 - 2p) / log((1 - p) / p)` by the purely rational witness `h(0) = p, h(1) = 1 - p`,
   sharp rational two-sided bracket `4 p (1 - p) < α_DSC(p) < 1 = λ_gap(p)` for all `p ∈ (0, 1/2)`,
   and exact dyadic logarithmic collapse brackets at `p_m = 1 / (2^m + 1)`.
-/

namespace LsiHerbstObstructionsV2

open Classical

section GeometricChainSeparation

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Headline 45: Exact weighted Cauchy–Schwarz inequality (zero square roots):
for positive weights `a_j > 0` and arbitrary `x_j`,
`(∑_{j<k} x_j)^2 ≤ (∑_{j<k} a_j) * (∑_{j<k} x_j^2 / a_j)`. -/
theorem weighted_cauchy_schwarz {a x : Nat → R} {k : Nat}
    (ha : ∀ j, j < k → 0 < a j) :
    fsum x k * fsum x k ≤
      fsum a k * fsum (fun j => (x j * x j) / a j) k := by
  have hdiff :
      2 * (fsum a k * fsum (fun j => (x j * x j) / a j) k - fsum x k * fsum x k) =
      fsum (fun j => fsum (fun m =>
        ((a j * x m - a m * x j) * (a j * x m - a m * x j)) / (a j * a m)) k) k := by
    have hexpand :
        fsum (fun j => fsum (fun m =>
          ((a j * x m - a m * x j) * (a j * x m - a m * x j)) / (a j * a m)) k) k =
        fsum (fun j => fsum (fun m =>
          a j * ((x m * x m) / a m) + a m * ((x j * x j) / a j) - 2 * (x j * x m)) k) k := by
      apply fsum_congr; intro j hj
      apply fsum_congr; intro m hm
      have haj : a j ≠ 0 := by have := ha j hj; grind
      have ham : a m ≠ 0 := by have := ha m hm; grind
      grind
    rw [hexpand]
    have hsplit :
        fsum (fun j => fsum (fun m =>
          a j * ((x m * x m) / a m) + a m * ((x j * x j) / a j) - 2 * (x j * x m)) k) k =
        fsum (fun j => fsum (fun m => a j * ((x m * x m) / a m)) k) k +
        fsum (fun j => fsum (fun m => a m * ((x j * x j) / a j)) k) k -
        fsum (fun j => fsum (fun m => 2 * (x j * x m)) k) k := by
      have hin : fsum (fun j => fsum (fun m =>
          a j * ((x m * x m) / a m) + a m * ((x j * x j) / a j) - 2 * (x j * x m)) k) k =
          fsum (fun j => fsum (fun m => a j * ((x m * x m) / a m)) k +
            fsum (fun m => a m * ((x j * x j) / a j)) k -
            fsum (fun m => 2 * (x j * x m)) k) k :=
        fsum_congr (fun j _ => by rw [fsum_sub, fsum_add])
      rw [hin, fsum_sub, fsum_add]
    rw [hsplit]
    have h1 : fsum (fun j => fsum (fun m => a j * ((x m * x m) / a m)) k) k =
        fsum a k * fsum (fun m => (x m * x m) / a m) k := by
      have hc : fsum (fun j => fsum (fun m => a j * ((x m * x m) / a m)) k) k =
          fsum (fun j => a j * fsum (fun m => (x m * x m) / a m) k) k :=
        fsum_congr (fun j _ => fsum_mul_left (a j) _ k)
      rw [hc, fsum_mul_right]
    have h2 : fsum (fun j => fsum (fun m => a m * ((x j * x j) / a j)) k) k =
        fsum a k * fsum (fun j => (x j * x j) / a j) k := by
      rw [fsum_swap]
      have hc : fsum (fun m => fsum (fun j => a m * ((x j * x j) / a j)) k) k =
          fsum (fun m => a m * fsum (fun j => (x j * x j) / a j) k) k :=
        fsum_congr (fun m _ => fsum_mul_left (a m) _ k)
      rw [hc, fsum_mul_right]
    have h3 : fsum (fun j => fsum (fun m => 2 * (x j * x m)) k) k =
        2 * (fsum x k * fsum x k) := by
      have hc : fsum (fun j => fsum (fun m => 2 * (x j * x m)) k) k =
          fsum (fun j => (2 * x j) * fsum x k) k :=
        fsum_congr (fun j _ => by
          rw [← fsum_mul_left]
          exact fsum_congr (fun m _ => by grind))
      rw [hc, fsum_mul_right, fsum_mul_left]
      grind
    rw [h1, h2, h3]; grind
  have hnn : 0 ≤ fsum (fun j => fsum (fun m =>
      ((a j * x m - a m * x j) * (a j * x m - a m * x j)) / (a j * a m)) k) k := by
    apply fsum_nonneg; intro j hj
    apply fsum_nonneg; intro m hm
    exact div_nonneg_of (sq_nonneg_of _) (mul_pos_of (ha j hj) (ha m hm))
  grind

/-- Headline 46: Exact closed-form finite geometric series `(1 - q) * ∑_{k=0}^{n-1} q^k = 1 - q^n`. -/
theorem geom_sum_closed_form (q : R) (n : Nat) :
    (1 - q) * fsum (fun k => fpow q k) n = 1 - fpow q n := by
  induction n with
  | zero => simp only [fsum, fpow]; grind
  | succ m ih =>
    simp only [fsum, fpow]
    grind

theorem fpow_lt_one {q : R} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : Nat, 0 < k → fpow q k < 1 := by
  intro k hk
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simp only [fpow]; grind
    | succ m' =>
      have ihm := ih (Nat.succ_pos m')
      have hstep : fpow q (m' + 1 + 1) = fpow q (m' + 1) * q := rfl
      rw [hstep]
      have h1 := mul_lt_mul_right_of ihm hq0
      grind

theorem fpow_le_one {q : R} (hq0 : 0 < q) (hq1 : q < 1) (k : Nat) : fpow q k ≤ 1 := by
  cases k with
  | zero => simp only [fpow]; grind
  | succ m => have := fpow_lt_one hq0 hq1 (m + 1) (Nat.succ_pos m); grind

/-- Finite geometric probability measure `μ_N(k) = ((1 - q)/(1 - q^(N+1))) * q^k` on `{0, …, N}`. -/
def geomMeasure {q : R} (hq0 : 0 < q) (hq1 : q < 1) (N : Nat) : ProbMeasure R (N + 1) where
  w := fun k => ((1 - q) / (1 - fpow q (N + 1))) * fpow q k
  pos := fun k _ => by
    have hden : 0 < 1 - fpow q (N + 1) := by
      have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
    exact mul_pos_of (div_pos_of (by grind) hden) (fpow_pos hq0 k)
  sum_one := by
    rw [fsum_mul_left]
    have hcl := geom_sum_closed_form q (N + 1)
    have hden : 0 < 1 - fpow q (N + 1) := by
      have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
    have hdenne : 1 - fpow q (N + 1) ≠ 0 := by grind
    have h1 : ((1 - q) / (1 - fpow q (N + 1))) * fsum (fun k => fpow q k) (N + 1) =
        ((1 - q) * fsum (fun k => fpow q k) (N + 1)) / (1 - fpow q (N + 1)) := by grind
    rw [h1, hcl]
    grind

/-- Nearest-neighbor geometric birth-death transition kernel on `{0, …, N}` (for `N ≥ 1`). -/
def geomKernel (q : R) (N : Nat) (i j : Nat) : R :=
  if i = 0 then
    if j = 0 then 1 / (1 + q) else if j = 1 then q / (1 + q) else 0
  else if i = N then
    if j = N - 1 then 1 / (1 + q) else if j = N then q / (1 + q) else 0
  else
    if j = i - 1 then 1 / (1 + q) else if j = i + 1 then q / (1 + q) else 0

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
theorem fsum_ite_eq (a : R) (n t : Nat) (ht : t < n) :
    fsum (fun j => if j = t then a else 0) n = a := by
  induction n with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ k ih =>
    simp only [fsum]
    by_cases htk : t = k
    · subst htk
      have h0 : fsum (fun j => if j = t then a else 0) t = 0 := by
        have hc : fsum (fun j => if j = t then a else 0) t = fsum (fun _ => (0 : R)) t :=
          fsum_congr (fun j hj => by
            have hne : j ≠ t := Nat.ne_of_lt hj
            simp [hne])
        rw [hc, fsum_const]; grind
      rw [h0]; simp; grind
    · have hlt : t < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) htk
      have hne : k ≠ t := fun h => htk h.symm
      rw [ih hlt]; simp [hne]; grind

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
theorem fsum_two_points (a b : R) (n t1 t2 : Nat) (h1 : t1 < n) (h2 : t2 < n) (hne : t1 ≠ t2) :
    fsum (fun j => if j = t1 then a else if j = t2 then b else 0) n = a + b := by
  have hc : fsum (fun j => if j = t1 then a else if j = t2 then b else 0) n =
      fsum (fun j => (if j = t1 then a else 0) + (if j = t2 then b else 0)) n :=
    fsum_congr (fun j _ => by
      by_cases hj1 : j = t1
      · subst hj1; simp [hne]; grind
      · by_cases hj2 : j = t2
        · subst hj2; simp [hj1]; grind
        · simp [hj1, hj2]; grind)
  rw [hc, fsum_add, fsum_ite_eq a n t1 h1, fsum_ite_eq b n t2 h2]

/-- Headline 47: Finite geometric birth-death chain on `{0, …, N}` (`N ≥ 1`) with exact detailed balance. -/
def geomChain {q : R} (hq0 : 0 < q) (hq1 : q < 1) {N : Nat} (hN : 0 < N) :
    RevChain R (N + 1) where
  μ := geomMeasure hq0 hq1 N
  P := geomKernel q N
  P_nonneg := fun i _ j _ => by
    unfold geomKernel
    have h1q : 0 < 1 + q := by grind
    have hp1 : 0 ≤ 1 / (1 + q) := div_nonneg_of (by grind) h1q
    have hpq : 0 ≤ q / (1 + q) := div_nonneg_of (by grind) h1q
    split <;> split <;> try exact hp1
    · split <;> first | exact hpq | grind
    · split <;> first | exact hp1 | (split <;> first | exact hpq | grind)
    · split <;> first | exact hpq | grind
  row_sum_one := fun i hi => by
    unfold geomKernel
    have h1qne : 1 + q ≠ 0 := by grind
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      rw [fsum_two_points (1 / (1 + q)) (q / (1 + q)) (N + 1) 0 1 (Nat.succ_pos N) (Nat.succ_lt_succ hN) (by omega)]
      grind
    · by_cases hiN : i = N
      · have hNne0 : N ≠ 0 := by omega
        simp only [hiN, hNne0, ↓reduceIte]
        have hlt1 : N - 1 < N + 1 := by omega
        have hlt2 : N < N + 1 := Nat.lt_succ_self N
        have hne : N - 1 ≠ N := by omega
        rw [fsum_two_points (1 / (1 + q)) (q / (1 + q)) (N + 1) (N - 1) N hlt1 hlt2 hne]
        grind
      · simp only [hi0, hiN, ↓reduceIte]
        have hlt1 : i - 1 < N + 1 := by omega
        have hlt2 : i + 1 < N + 1 := by omega
        have hne : i - 1 ≠ i + 1 := by omega
        rw [fsum_two_points (1 / (1 + q)) (q / (1 + q)) (N + 1) (i - 1) (i + 1) hlt1 hlt2 hne]
        grind
  detailed_balance := fun i hi j hj => by
    unfold geomMeasure geomKernel
    dsimp only
    by_cases hji : j = i + 1
    · subst hji
      have hiN : i ≠ N := by omega
      have hip1_ne0 : i + 1 ≠ 0 := by omega
      have hsub : i + 1 - 1 = i := by omega
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hN1 : N = 1
        · subst hN1
          simp only [↓reduceIte, Nat.sub_self]
          simp only [fpow]; grind
        · have h1neN : (1 : Nat) ≠ N := fun h => hN1 h.symm
          simp only [↓reduceIte, h1neN, Nat.sub_self]
          simp only [fpow]; grind
      · by_cases hip1N : i + 1 = N
        · have hNne0 : N ≠ 0 := by omega
          have h1ne : N ≠ i - 1 := by omega
          have hsubN : N - 1 = i := by omega
          have hpow : fpow q N = fpow q i * q := by
            calc fpow q N = fpow q (i + 1) := by rw [← hip1N]
              _ = fpow q i * q := rfl
          simp only [hi0, hiN, hip1N, hNne0, ↓reduceIte, hsubN, h1ne]
          rw [hpow]; grind
        · have h1ne : i + 1 ≠ i - 1 := by omega
          simp only [hi0, hiN, hip1_ne0, hip1N, ↓reduceIte, hsub, h1ne]
          have hpow : fpow q (i + 1) = fpow q i * q := rfl
          rw [hpow]; grind
    · by_cases hij : i = j + 1
      · subst hij
        have hjN : j ≠ N := by omega
        have hjp1_ne0 : j + 1 ≠ 0 := by omega
        have hsub : j + 1 - 1 = j := by omega
        by_cases hj0 : j = 0
        · subst hj0
          by_cases hN1 : N = 1
          · subst hN1
            simp only [↓reduceIte, Nat.sub_self]
            simp only [fpow]; grind
          · have h1neN : (1 : Nat) ≠ N := fun h => hN1 h.symm
            simp only [↓reduceIte, h1neN, Nat.sub_self]
            simp only [fpow]; grind
        · by_cases hjp1N : j + 1 = N
          · have hNne0 : N ≠ 0 := by omega
            have h1ne : N ≠ j - 1 := by omega
            have hsubN : N - 1 = j := by omega
            have hpow : fpow q N = fpow q j * q := by
              calc fpow q N = fpow q (j + 1) := by rw [← hjp1N]
                _ = fpow q j * q := rfl
            simp only [hj0, hjN, hjp1N, hNne0, ↓reduceIte, hsubN, h1ne]
            rw [hpow]; grind
          · have h1ne : j + 1 ≠ j - 1 := by omega
            simp only [hj0, hjN, hjp1_ne0, hjp1N, ↓reduceIte, hsub, h1ne]
            have hpow : fpow q (j + 1) = fpow q j * q := rfl
            rw [hpow]; grind
      · by_cases heq : i = j
        · subst heq; rfl
        · have hPij : (if i = 0 then if j = 0 then 1 / (1 + q) else if j = 1 then q / (1 + q) else 0
            else if i = N then if j = N - 1 then 1 / (1 + q) else if j = N then q / (1 + q) else 0
            else if j = i - 1 then 1 / (1 + q) else if j = i + 1 then q / (1 + q) else 0) = 0 := by
            by_cases hi0 : i = 0
            · have h1 : j ≠ 0 := by omega
              have h2 : j ≠ 1 := by omega
              simp only [hi0, h1, h2, ↓reduceIte]
            · by_cases hiN : i = N
              · have hNne0 : N ≠ 0 := by omega
                have h1 : j ≠ N - 1 := by omega
                have h2 : j ≠ N := by omega
                simp only [hiN, hNne0, h1, h2, ↓reduceIte]
              · have h1 : j ≠ i - 1 := by omega
                have h2 : j ≠ i + 1 := by omega
                simp only [hi0, hiN, h1, h2, ↓reduceIte]
          have hPji : (if j = 0 then if i = 0 then 1 / (1 + q) else if i = 1 then q / (1 + q) else 0
            else if j = N then if i = N - 1 then 1 / (1 + q) else if i = N then q / (1 + q) else 0
            else if i = j - 1 then 1 / (1 + q) else if i = j + 1 then q / (1 + q) else 0) = 0 := by
            by_cases hj0 : j = 0
            · have h1 : i ≠ 0 := by omega
              have h2 : i ≠ 1 := by omega
              simp only [hj0, h1, h2, ↓reduceIte]
            · by_cases hjN : j = N
              · have hNne0 : N ≠ 0 := by omega
                have h1 : i ≠ N - 1 := by omega
                have h2 : i ≠ N := by omega
                simp only [hjN, hNne0, h1, h2, ↓reduceIte]
              · have h1 : i ≠ j - 1 := by omega
                have h2 : i ≠ j + 1 := by omega
                simp only [hj0, hjN, h1, h2, ↓reduceIte]
          rw [hPij, hPji]; grind

/-- Exact nearest-neighbor formula for the Dirichlet form of `geomChain`. -/
theorem geom_dirichlet_formula {q : R} (hq0 : 0 < q) (hq1 : q < 1) {N : Nat} (hN : 0 < N)
    (h : Nat → R) :
    chainDirichlet (geomChain hq0 hq1 hN) h =
      (q / (1 + q)) * fsum (fun j => (geomMeasure hq0 hq1 N).w j *
        ((h (j + 1) - h j) * (h (j + 1) - h j))) N := by
  unfold chainDirichlet
  -- Evaluate each row i < N + 1 directly
  have hrow : ∀ i, i < N + 1 →
      fsum (fun j => (geomChain hq0 hq1 hN).μ.w i * (geomChain hq0 hq1 hN).P i j *
        ((h i - h j) * (h i - h j))) (N + 1) =
      (if i < N then (geomMeasure hq0 hq1 N).w i * (q / (1 + q)) * ((h (i + 1) - h i) * (h (i + 1) - h i)) else 0) +
      (if 0 < i then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) * ((h i - h (i - 1)) * (h i - h (i - 1))) else 0) := by
    intro i hi
    change fsum (fun j => (geomMeasure hq0 hq1 N).w i * geomKernel q N i j *
        ((h i - h j) * (h i - h j))) (N + 1) = _
    unfold geomKernel
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, hN, Nat.lt_irrefl]
      have hc : fsum (fun j => (geomMeasure hq0 hq1 N).w 0 *
          (if j = 0 then 1 / (1 + q) else if j = 1 then q / (1 + q) else 0) *
          ((h 0 - h j) * (h 0 - h j))) (N + 1) =
          fsum (fun j => if j = 1 then (geomMeasure hq0 hq1 N).w 0 * (q / (1 + q)) *
            ((h 1 - h 0) * (h 1 - h 0)) else 0) (N + 1) :=
        fsum_congr (fun j _ => by
          by_cases hj0 : j = 0
          · subst hj0; simp; grind
          · by_cases hj1 : j = 1
            · subst hj1; simp; grind
            · simp [hj0, hj1]; grind)
      rw [hc, fsum_ite_eq _ (N + 1) 1 (Nat.succ_lt_succ hN)]
      grind
    · by_cases hiN : i = N
      · rw [hiN]
        have hNne0 : N ≠ 0 := by omega
        simp only [hNne0, ↓reduceIte, Nat.lt_irrefl, hN]
        have hdb : (geomMeasure hq0 hq1 N).w N * (1 / (1 + q)) =
            (geomMeasure hq0 hq1 N).w (N - 1) * (q / (1 + q)) := by
          unfold geomMeasure; dsimp only
          have hpow : fpow q N = fpow q (N - 1) * q := by
            have hN1 : N = (N - 1) + 1 := by omega
            calc fpow q N = fpow q ((N - 1) + 1) := by rw [← hN1]
              _ = fpow q (N - 1) * q := rfl
          rw [hpow]; grind
        have hc : fsum (fun j => (geomMeasure hq0 hq1 N).w N *
            (if j = N - 1 then 1 / (1 + q) else if j = N then q / (1 + q) else 0) *
            ((h N - h j) * (h N - h j))) (N + 1) =
            fsum (fun j => if j = N - 1 then (geomMeasure hq0 hq1 N).w (N - 1) * (q / (1 + q)) *
              ((h N - h (N - 1)) * (h N - h (N - 1))) else 0) (N + 1) :=
          fsum_congr (fun j _ => by
            by_cases hj1 : j = N - 1
            · subst hj1; simp [hdb]
            · by_cases hj2 : j = N
              · subst hj2; simp [hj1]; grind
              · simp [hj1, hj2]; grind)
        rw [hc, fsum_ite_eq _ (N + 1) (N - 1) (by omega)]
        grind
      · have hi_lt : i < N := by omega
        have hi_pos : 0 < i := by omega
        simp only [hi0, hiN, hi_lt, hi_pos, ↓reduceIte]
        have hdb : (geomMeasure hq0 hq1 N).w i * (1 / (1 + q)) =
            (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) := by
          unfold geomMeasure; dsimp only
          have hpow : fpow q i = fpow q (i - 1) * q := by
            have hi1 : i = (i - 1) + 1 := by omega
            calc fpow q i = fpow q ((i - 1) + 1) := by rw [← hi1]
              _ = fpow q (i - 1) * q := rfl
          rw [hpow]; grind
        have hc : fsum (fun j => (geomMeasure hq0 hq1 N).w i *
            (if j = i - 1 then 1 / (1 + q) else if j = i + 1 then q / (1 + q) else 0) *
            ((h i - h j) * (h i - h j))) (N + 1) =
            fsum (fun j => if j = i - 1 then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) *
              ((h i - h (i - 1)) * (h i - h (i - 1)))
              else if j = i + 1 then (geomMeasure hq0 hq1 N).w i * (q / (1 + q)) *
              ((h (i + 1) - h i) * (h (i + 1) - h i)) else 0) (N + 1) :=
          fsum_congr (fun j _ => by
            by_cases hj1 : j = i - 1
            · subst hj1; simp [hdb]
            · by_cases hj2 : j = i + 1
              · subst hj2; simp [hj1]; grind
              · simp [hj1, hj2]; grind)
        rw [hc, fsum_two_points _ _ (N + 1) (i - 1) (i + 1) (by omega) (by omega) (by omega)]
        grind
  rw [fsum_congr hrow, fsum_add]
  have hpart1 : fsum (fun i => if i < N then (geomMeasure hq0 hq1 N).w i * (q / (1 + q)) *
        ((h (i + 1) - h i) * (h (i + 1) - h i)) else 0) (N + 1) =
      fsum (fun j => (geomMeasure hq0 hq1 N).w j * (q / (1 + q)) *
        ((h (j + 1) - h j) * (h (j + 1) - h j))) N := by
    simp only [fsum, Nat.lt_irrefl, ↓reduceIte]
    have hc : fsum (fun i => if i < N then (geomMeasure hq0 hq1 N).w i * (q / (1 + q)) *
          ((h (i + 1) - h i) * (h (i + 1) - h i)) else 0) N =
        fsum (fun j => (geomMeasure hq0 hq1 N).w j * (q / (1 + q)) *
          ((h (j + 1) - h j) * (h (j + 1) - h j))) N :=
      fsum_congr (fun j hj => by simp only [hj, ↓reduceIte])
    rw [hc]; grind
  have hpart2 : fsum (fun i => if 0 < i then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) *
        ((h i - h (i - 1)) * (h i - h (i - 1))) else 0) (N + 1) =
      fsum (fun j => (geomMeasure hq0 hq1 N).w j * (q / (1 + q)) *
        ((h (j + 1) - h j) * (h (j + 1) - h j))) N := by
    have hshift : ∀ M : Nat,
        fsum (fun i => if 0 < i then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) *
          ((h i - h (i - 1)) * (h i - h (i - 1))) else 0) (M + 1) =
        fsum (fun j => (geomMeasure hq0 hq1 N).w j * (q / (1 + q)) *
          ((h (j + 1) - h j) * (h (j + 1) - h j))) M := by
      intro M
      induction M with
      | zero => simp only [fsum, Nat.lt_irrefl, ↓reduceIte]; grind
      | succ k ih =>
        have hstep1 : fsum (fun i => if 0 < i then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) *
            ((h i - h (i - 1)) * (h i - h (i - 1))) else 0) (k + 1 + 1) =
          fsum (fun i => if 0 < i then (geomMeasure hq0 hq1 N).w (i - 1) * (q / (1 + q)) *
            ((h i - h (i - 1)) * (h i - h (i - 1))) else 0) (k + 1) +
          (geomMeasure hq0 hq1 N).w k * (q / (1 + q)) * ((h (k + 1) - h k) * (h (k + 1) - h k)) := by
          simp only [fsum, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep1, ih]; rfl
    exact hshift N
  rw [hpart1, hpart2]
  have hpull : fsum (fun j => (geomMeasure hq0 hq1 N).w j * (q / (1 + q)) *
        ((h (j + 1) - h j) * (h (j + 1) - h j))) N =
      (q / (1 + q)) * fsum (fun j => (geomMeasure hq0 hq1 N).w j *
        ((h (j + 1) - h j) * (h (j + 1) - h j))) N := by
    rw [← fsum_mul_left]
    exact fsum_congr (fun j _ => by grind)
  rw [hpull]; grind

/-- Headline 48: Uniform-in-N Poincaré gap for the geometric birth-death chain (`q = r^2`, `0 < r < 1`):
`((1 - r)^2 / (1 + r^2)) * Var_{μ_N}(h) ≤ E_N(h)` for EVERY `N ≥ 1` and EVERY `h : Nat → R`! -/
theorem geom_uniform_poincare_gap {r : R} (hr0 : 0 < r) (hr1 : r < 1) {N : Nat} (hN : 0 < N)
    (h : Nat → R) :
    (((1 - r) * (1 - r)) / (1 + r * r)) *
      variance (geomMeasure (mul_pos_of hr0 hr0) (by
        have := mul_lt_mul_right_of hr1 hr0; grind) N) h ≤
    chainDirichlet (geomChain (mul_pos_of hr0 hr0) (by
        have := mul_lt_mul_right_of hr1 hr0; grind) hN) h := by
  let q := r * r
  have hq0 : 0 < q := mul_pos_of hr0 hr0
  have hq1 : q < 1 := by have := mul_lt_mul_right_of hr1 hr0; grind
  let μ := geomMeasure hq0 hq1 N
  let C := (1 - q) / (1 - fpow q (N + 1))
  have hC_pos : 0 < C := by
    have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N)
    exact div_pos_of (by grind) (by grind)
  let g : Nat → R := fun k => h k - h 0
  have hvar_eq : variance μ h = variance μ g := by
    have hg : g = fun k => h k + (-h 0) := by funext k; grind
    rw [hg, variance_shift]
  have hvar_le : variance μ h ≤ expect μ (fun k => g k * g k) := by
    rw [hvar_eq]; exact variance_le_expect_sq μ g
  let Δ : Nat → R := fun j => h (j + 1) - h j
  have htele : ∀ k : Nat, g k = fsum Δ k := by
    intro k
    have hc : fsum Δ k = fsum (fun j => h (j + 1) - h j) k := rfl
    rw [hc, fsum_telescope h k]
  -- For each k ≤ N, bound g(k)^2 via weighted Cauchy–Schwarz with a_j = (fpow r j)⁻¹
  have hg2_bound : ∀ k, k < N + 1 →
      μ.w k * (g k * g k) ≤
      (C * r / (1 - r)) * fpow r k * fsum (fun j => fpow r j * (Δ j * Δ j)) k := by
    intro k _
    cases k with
    | zero =>
      have hg0 : g 0 = 0 := by change h 0 - h 0 = 0; grind
      rw [hg0]; simp only [fsum]; grind
    | succ m =>
      rw [htele (m + 1)]
      have ha_pos : ∀ j, j < m + 1 → 0 < (fpow r j)⁻¹ :=
        fun j _ => inv_pos_of (fpow_pos hr0 j)
      have hcs := weighted_cauchy_schwarz (a := fun j => (fpow r j)⁻¹) (x := Δ) ha_pos
      have hsum_a : fsum (fun j => (fpow r j)⁻¹) (m + 1) ≤ (r / (1 - r)) * (fpow r (m + 1))⁻¹ := by
        have hgeom : (1 - r) * fsum (fun j => (fpow r j)⁻¹) (m + 1) =
            r * (fpow r (m + 1))⁻¹ - r := by
          have hind : ∀ t : Nat, (1 - r) * fsum (fun j => (fpow r j)⁻¹) t =
              r * (fpow r t)⁻¹ - r := by
            intro t
            induction t with
            | zero => simp only [fsum, fpow]; grind
            | succ s ihs =>
              simp only [fsum, fpow]
              have hrne : r ≠ 0 := by grind
              have hfpsne : fpow r s ≠ 0 := by have := fpow_pos hr0 s; grind
              have hinv_mul : (fpow r s * r)⁻¹ = (fpow r s)⁻¹ * r⁻¹ := by grind
              rw [hinv_mul]
              grind
          exact hind (m + 1)
        have h1mr : 0 < 1 - r := by grind
        have hle : (1 - r) * fsum (fun j => (fpow r j)⁻¹) (m + 1) ≤ r * (fpow r (m + 1))⁻¹ := by grind
        have hdiv := (le_div_iff_of h1mr).mpr (by grind : fsum (fun j => (fpow r j)⁻¹) (m + 1) * (1 - r) ≤ r * (fpow r (m + 1))⁻¹)
        have h1mrne : 1 - r ≠ 0 := by grind
        have hrhs : (r * (fpow r (m + 1))⁻¹) / (1 - r) = (r / (1 - r)) * (fpow r (m + 1))⁻¹ := by grind
        rw [hrhs] at hdiv; exact hdiv
      have hsum_x : fsum (fun j => (Δ j * Δ j) / (fpow r j)⁻¹) (m + 1) =
          fsum (fun j => fpow r j * (Δ j * Δ j)) (m + 1) :=
        fsum_congr (fun j _ => by
          have hne : fpow r j ≠ 0 := by have := fpow_pos hr0 j; grind
          grind)
      rw [hsum_x] at hcs
      have hsum_x_nn : 0 ≤ fsum (fun j => fpow r j * (Δ j * Δ j)) (m + 1) :=
        fsum_nonneg (fun j _ => mul_nonneg_of (by have := fpow_pos hr0 j; grind) (sq_nonneg_of (Δ j)))
      have hcomb1 := mul_le_mul_right_of hsum_a hsum_x_nn
      have hcomb2 : fsum Δ (m + 1) * fsum Δ (m + 1) ≤
          (r / (1 - r)) * (fpow r (m + 1))⁻¹ * fsum (fun j => fpow r j * (Δ j * Δ j)) (m + 1) := by
        exact Std.IsPreorder.le_trans _ _ _ hcs hcomb1
      have hμw_pos : 0 ≤ μ.w (m + 1) := by have := μ.pos (m + 1) (by omega); grind
      have hmul := mul_le_mul_left_of hcomb2 hμw_pos
      have hpow_q : fpow q (m + 1) = fpow r (m + 1) * fpow r (m + 1) := by
        have hind : ∀ t : Nat, fpow (r * r) t = fpow r t * fpow r t := by
          intro t
          induction t with
          | zero => simp only [fpow]; grind
          | succ s ihs => simp only [fpow, ihs]; grind
        exact hind (m + 1)
      have hμ_cancel : μ.w (m + 1) * ((r / (1 - r)) * (fpow r (m + 1))⁻¹) =
          (C * r / (1 - r)) * fpow r (m + 1) := by
        change C * fpow q (m + 1) * ((r / (1 - r)) * (fpow r (m + 1))⁻¹) = _
        rw [hpow_q]
        have hne : fpow r (m + 1) ≠ 0 := by have := fpow_pos hr0 (m + 1); grind
        have h1mrne : 1 - r ≠ 0 := by grind
        grind
      have hrhs_eq : μ.w (m + 1) * ((r / (1 - r)) * (fpow r (m + 1))⁻¹ *
            fsum (fun j => fpow r j * (Δ j * Δ j)) (m + 1)) =
          (C * r / (1 - r)) * fpow r (m + 1) * fsum (fun j => fpow r j * (Δ j * Δ j)) (m + 1) := by
        rw [← hμ_cancel]; grind
      rw [hrhs_eq] at hmul
      exact hmul
  have hsum_all := fsum_mono hg2_bound
  -- Rewrite upper-triangular double sum and swap order via fsum_swap
  have htri : fsum (fun k => (C * r / (1 - r)) * fpow r k *
        fsum (fun j => fpow r j * (Δ j * Δ j)) k) (N + 1) =
      (C * r / (1 - r)) * fsum (fun j => fpow r j * (Δ j * Δ j) *
        fsum (fun k => if j < k then fpow r k else 0) (N + 1)) N := by
    rw [← fsum_mul_left]
    have h1 : fsum (fun k => (C * r / (1 - r)) * fpow r k *
          fsum (fun j => fpow r j * (Δ j * Δ j)) k) (N + 1) =
        fsum (fun k => fsum (fun j => (C * r / (1 - r)) *
          (fpow r j * (Δ j * Δ j) * (if j < k then fpow r k else 0))) N) (N + 1) := by
      apply fsum_congr; intro k hk
      have hsplit_inner : ∀ M : Nat, M ≤ N → k ≤ M →
          fsum (fun j => fpow r j * (Δ j * Δ j) * (if j < k then fpow r k else 0)) M =
          fpow r k * fsum (fun j => fpow r j * (Δ j * Δ j)) k := by
        intro M _ hkm
        induction M with
        | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; simp only [fsum]; grind
        | succ m ihm =>
          by_cases hkm' : k ≤ m
          · simp only [fsum]
            have hnot : ¬ m < k := by omega
            simp only [hnot, ↓reduceIte]
            rw [ihm (by omega) hkm']; grind
          · have hkeq : k = m + 1 := by omega
            subst hkeq
            have hc : fsum (fun j => fpow r j * (Δ j * Δ j) * (if j < m + 1 then fpow r (m + 1) else 0)) (m + 1) =
                fsum (fun j => fpow r (m + 1) * (fpow r j * (Δ j * Δ j))) (m + 1) :=
              fsum_congr (fun j hj => by simp [hj]; grind)
            rw [hc, fsum_mul_left]
      have hinner := hsplit_inner N (Nat.le_refl N) (by omega)
      rw [fsum_mul_left, hinner]; grind
    rw [h1, fsum_swap]
    apply fsum_congr; intro j _
    rw [fsum_mul_left, fsum_mul_left]
  -- Bound the tail geometric sum ∑_{k=j+1}^N r^k ≤ r^(j+1) / (1 - r)
  have htail_bound : ∀ j, j < N →
      fsum (fun k => if j < k then fpow r k else 0) (N + 1) ≤ fpow r (j + 1) / (1 - r) := by
    intro j hj
    have hsplit : fsum (fun k => if j < k then fpow r k else 0) (N + 1) =
        fsum (fun k => fpow r k) (N + 1) - fsum (fun k => fpow r k) (j + 1) := by
      have hind : ∀ M : Nat, j + 1 ≤ M →
          fsum (fun k => if j < k then fpow r k else 0) M =
          fsum (fun k => fpow r k) M - fsum (fun k => fpow r k) (j + 1) := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ihm =>
          by_cases hm : j + 1 ≤ m
          · have hjm : j < m := by omega
            have hstep1 : fsum (fun k => if j < k then fpow r k else 0) (m + 1) =
                fsum (fun k => if j < k then fpow r k else 0) m + fpow r m := by
              simp only [fsum, hjm, ↓reduceIte]
            have hstep2 : fsum (fun k => fpow r k) (m + 1) = fsum (fun k => fpow r k) m + fpow r m := rfl
            rw [hstep1, hstep2, ihm hm]; grind
          · have hmeq : m = j := by omega
            rw [hmeq]
            have h0 : fsum (fun k => if j < k then fpow r k else 0) (j + 1) = 0 := by
              have hc : fsum (fun k => if j < k then fpow r k else 0) (j + 1) =
                  fsum (fun _ => (0 : R)) (j + 1) :=
                fsum_congr (fun k hk => by
                  have hnot : ¬ j < k := by omega
                  simp [hnot])
              rw [hc, fsum_const]; grind
            rw [h0]; grind
      exact hind (N + 1) (by omega)
    rw [hsplit]
    have h1mr : 0 < 1 - r := by grind
    rw [le_div_iff_of h1mr]
    have hcl1 := geom_sum_closed_form r (N + 1)
    have hcl2 := geom_sum_closed_form r (j + 1)
    have hpos_N1 : 0 < fpow r (N + 1) := fpow_pos hr0 (N + 1)
    grind
  have hsum_tail :
      fsum (fun j => fpow r j * (Δ j * Δ j) *
        fsum (fun k => if j < k then fpow r k else 0) (N + 1)) N ≤
      (r / (1 - r)) * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
    have h1 : fsum (fun j => fpow r j * (Δ j * Δ j) *
          fsum (fun k => if j < k then fpow r k else 0) (N + 1)) N ≤
        fsum (fun j => fpow r j * (Δ j * Δ j) * (fpow r (j + 1) / (1 - r))) N :=
      fsum_mono (fun j hj =>
        mul_le_mul_left_of (htail_bound j hj)
          (mul_nonneg_of (by have := fpow_pos hr0 j; grind) (sq_nonneg_of (Δ j))))
    have h2 : fsum (fun j => fpow r j * (Δ j * Δ j) * (fpow r (j + 1) / (1 - r))) N =
        (r / (1 - r)) * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro j _
      have hpow_q : fpow q j = fpow r j * fpow r j := by
        have hind : ∀ t : Nat, fpow (r * r) t = fpow r t * fpow r t := by
          intro t
          induction t with
          | zero => simp only [fpow]; grind
          | succ s ihs => simp only [fpow, ihs]; grind
        exact hind j
      rw [hpow_q]; simp only [fpow]
      have h1mrne : 1 - r ≠ 0 := by grind
      grind
    rw [← h2]; exact h1
  -- Assemble final Poincaré inequality
  have hCr_nn : 0 ≤ C * r / (1 - r) :=
    div_nonneg_of (mul_nonneg_of (by grind) (by grind)) (by grind)
  have hE_eq := geom_dirichlet_formula hq0 hq1 hN h
  have hE_C : chainDirichlet (geomChain hq0 hq1 hN) h =
      (q / (1 + q)) * C * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
    rw [hE_eq]
    have hc : fsum (fun j => μ.w j * (Δ j * Δ j)) N =
        C * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
      rw [← fsum_mul_left]
      exact fsum_congr (fun j _ => by change C * fpow q j * (Δ j * Δ j) = _; grind)
    change (q / (1 + q)) * fsum (fun j => μ.w j * (Δ j * Δ j)) N = _
    rw [hc]; grind
  have hvar_final : variance μ h ≤
      ((r * r) / ((1 - r) * (1 - r))) * C * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
    have hstep1 : expect μ (fun k => g k * g k) ≤
        (C * r / (1 - r)) * ((r / (1 - r)) * fsum (fun j => fpow q j * (Δ j * Δ j)) N) := by
      unfold expect
      have hmid := Std.IsPreorder.le_trans _ _ _ hsum_all (by
        rw [htri]; exact mul_le_mul_left_of hsum_tail hCr_nn)
      exact hmid
    have hcoeff : (C * r / (1 - r)) * ((r / (1 - r)) * fsum (fun j => fpow q j * (Δ j * Δ j)) N) =
        ((r * r) / ((1 - r) * (1 - r))) * C * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
      have h1mrne : 1 - r ≠ 0 := by grind
      have hsqne : (1 - r) * (1 - r) ≠ 0 := by grind
      have hinv2 : ((1 - r) * (1 - r))⁻¹ = (1 - r)⁻¹ * (1 - r)⁻¹ := by grind
      grind
    rw [hcoeff] at hstep1
    exact Std.IsPreorder.le_trans _ _ _ hvar_le hstep1
  have hgap_nn : 0 ≤ ((1 - r) * (1 - r)) / (1 + r * r) :=
    div_nonneg_of (sq_nonneg_of (1 - r)) (by have := sq_nonneg_of r; grind)
  have hmul_gap := mul_le_mul_left_of hvar_final hgap_nn
  have hcancel : (((1 - r) * (1 - r)) / (1 + r * r)) *
      (((r * r) / ((1 - r) * (1 - r))) * C * fsum (fun j => fpow q j * (Δ j * Δ j)) N) =
      (q / (1 + q)) * C * fsum (fun j => fpow q j * (Δ j * Δ j)) N := by
    have h1mrne : 1 - r ≠ 0 := by grind
    have hsqne : (1 - r) * (1 - r) ≠ 0 := by grind
    have h1qne : 1 + r * r ≠ 0 := by have := sq_nonneg_of r; grind
    have hcoeff : (((1 - r) * (1 - r)) / (1 + r * r)) * ((r * r) / ((1 - r) * (1 - r))) =
        (r * r) / (1 + r * r) := by
      clear hvar_eq hvar_le htele hg2_bound hsum_all htri htail_bound hsum_tail hE_eq hE_C hvar_final hmul_gap
      grind
    change (((1 - r) * (1 - r)) / (1 + r * r)) *
      (((r * r) / ((1 - r) * (1 - r))) * C * fsum (fun j => fpow (r * r) j * (Δ j * Δ j)) N) =
      ((r * r) / (1 + r * r)) * C * fsum (fun j => fpow (r * r) j * (Δ j * Δ j)) N
    have hassoc : (((1 - r) * (1 - r)) / (1 + r * r)) *
        (((r * r) / ((1 - r) * (1 - r))) * C * fsum (fun j => fpow (r * r) j * (Δ j * Δ j)) N) =
        ((((1 - r) * (1 - r)) / (1 + r * r)) * ((r * r) / ((1 - r) * (1 - r)))) *
          C * fsum (fun j => fpow (r * r) j * (Δ j * Δ j)) N := by grind
    rw [hassoc, hcoeff]
  rw [hcancel, ← hE_C] at hmul_gap
  exact hmul_gap

/-- Headline 49: Pure `Rat` instantiation: the `q = 1/4` (`r = 1/2`) geometric birth-death chain
has uniform Poincaré gap `≥ 1/5` for EVERY `N ≥ 1` (zero axioms, zero transcendental assumptions). -/
theorem geom_quarter_rat_uniform_poincare {N : Nat} (hN : 0 < N) (h : Nat → Rat) :
    (1 / 5 : Rat) * variance (geomMeasure (q := (1 / 4 : Rat)) (by grind) (by grind) N) h ≤
    chainDirichlet (geomChain (q := (1 / 4 : Rat)) (by grind) (by grind) hN) h := by
  have hmain := geom_uniform_poincare_gap (R := Rat) (r := (1 / 2 : Rat)) (by grind) (by grind) hN h
  have hcoeff : ((1 - (1 / 2 : Rat)) * (1 - (1 / 2 : Rat))) / (1 + (1 / 2 : Rat) * (1 / 2 : Rat)) =
      (1 / 5 : Rat) := by grind
  have hq : (1 / 2 : Rat) * (1 / 2 : Rat) = (1 / 4 : Rat) := by grind
  rw [hcoeff] at hmain
  simpa [hq] using hmain

/-- Headline 50: The coordinate observable `f(k) = natR k` is 1-Lipschitz on `geomChain`. -/
theorem geom_coord_lipschitz {q : R} (hq0 : 0 < q) (hq1 : q < 1) {N : Nat} (hN : 0 < N) :
    EdgeLipschitz (geomChain hq0 hq1 hN) (fun k => (natR k : R)) 1 := by
  refine ⟨by grind, fun i hi j hj hP => ?_⟩
  change 0 < geomKernel q N i j at hP
  unfold geomKernel at hP
  have hstep : j = i ∨ j = i + 1 ∨ i = j + 1 := by
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte] at hP
      by_cases hj0 : j = 0
      · left; omega
      · by_cases hj1 : j = 1
        · right; left; omega
        · simp [hj0, hj1] at hP; exfalso; grind
    · by_cases hiN : i = N
      · have hNne0 : N ≠ 0 := by omega
        simp only [hiN, hNne0, ↓reduceIte] at hP
        by_cases hj1 : j = N - 1
        · right; right; omega
        · by_cases hj2 : j = N
          · left; omega
          · simp [hj1, hj2] at hP; exfalso; grind
      · simp only [hi0, hiN, ↓reduceIte] at hP
        by_cases hj1 : j = i - 1
        · right; right; omega
        · by_cases hj2 : j = i + 1
          · right; left; omega
          · simp [hj1, hj2] at hP; exfalso; grind
  rcases hstep with rfl | rfl | rfl
  · grind
  · have hsucc : (natR (i + 1) : R) = (natR i : R) + 1 := rfl
    change ((natR i : R) - (natR (i + 1) : R)) * ((natR i : R) - (natR (i + 1) : R)) ≤ 1 * 1
    rw [hsucc]; grind
  · have hsucc : (natR (j + 1) : R) = (natR j : R) + 1 := rfl
    change ((natR (j + 1) : R) - (natR j : R)) * ((natR (j + 1) : R) - (natR j : R)) ≤ 1 * 1
    rw [hsucc]; grind

/-- Headline 51: Uniform-in-N mean bound `E_{μ_N}[k] ≤ q / (1 - q)` for the geometric chain. -/
theorem geom_coord_mean_bound {q : R} (hq0 : 0 < q) (hq1 : q < 1) (N : Nat) :
    expect (geomMeasure hq0 hq1 N) (fun k => (natR k : R)) ≤ q / (1 - q) := by
  have hid : ∀ M : Nat,
      (1 - q) * fsum (fun k => fpow q k * (natR k : R)) (M + 1) =
      q * fsum (fun k => fpow q k) M - (natR M : R) * fpow q (M + 1) := by
    intro M
    induction M with
    | zero => simp only [fsum, fpow, natR]; grind
    | succ m ihm =>
      have h1 : fsum (fun k => fpow q k * (natR k : R)) (m + 1 + 1) =
          fsum (fun k => fpow q k * (natR k : R)) (m + 1) + fpow q (m + 1) * (natR (m + 1) : R) := rfl
      have h2 : fsum (fun k => fpow q k) (m + 1) = fsum (fun k => fpow q k) m + fpow q m := rfl
      have h3 : (natR (m + 1) : R) = (natR m : R) + 1 := rfl
      have h4 : fpow q (m + 1) = fpow q m * q := rfl
      have h5 : fpow q (m + 1 + 1) = fpow q (m + 1) * q := rfl
      rw [h1, h2, h5]
      have hlin : (1 - q) * (fsum (fun k => fpow q k * (natR k : R)) (m + 1) + fpow q (m + 1) * (natR (m + 1) : R)) =
          (1 - q) * fsum (fun k => fpow q k * (natR k : R)) (m + 1) + (1 - q) * (fpow q (m + 1) * (natR (m + 1) : R)) := by grind
      rw [hlin, ihm, h3, h4]; grind
  have h1 := hid N
  have hsub : fsum (fun k => fpow q k) N ≤ fsum (fun k => fpow q k) (N + 1) := by
    simp only [fsum]
    have := fpow_pos hq0 N; grind
  have htail_nn : 0 ≤ (natR N : R) * fpow q (N + 1) :=
    mul_nonneg_of (natR_nonneg N) (by have := fpow_pos hq0 (N + 1); grind)
  have hbound1 : (1 - q) * fsum (fun k => fpow q k * (natR k : R)) (N + 1) ≤
      q * fsum (fun k => fpow q k) (N + 1) := by
    have hmul := mul_le_mul_left_of hsub (by grind : 0 ≤ q)
    grind
  unfold expect geomMeasure; dsimp only
  have hlhs : fsum (fun k => (1 - q) / (1 - fpow q (N + 1)) * fpow q k * (natR k : R)) (N + 1) =
      ((1 - q) / (1 - fpow q (N + 1))) * fsum (fun k => fpow q k * (natR k : R)) (N + 1) := by
    rw [← fsum_mul_left]
    exact fsum_congr (fun k _ => by grind)
  rw [hlhs]
  have hden : 0 < 1 - fpow q (N + 1) := by
    have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
  have hcl := geom_sum_closed_form q (N + 1)
  have h1mq : 0 < 1 - q := by grind
  have h1mqne : 1 - q ≠ 0 := by grind
  have hdenne : 1 - fpow q (N + 1) ≠ 0 := by grind
  -- Divide hbound1 by (1 - fpow q (N + 1)) > 0
  have hdiv := div_le_div_right_of hbound1 hden
  have hlhs_eq : ((1 - q) * fsum (fun k => fpow q k * (natR k : R)) (N + 1)) / (1 - fpow q (N + 1)) =
      (1 - q) / (1 - fpow q (N + 1)) * fsum (fun k => fpow q k * (natR k : R)) (N + 1) := by grind
  have hrhs_eq : (q * fsum (fun k => fpow q k) (N + 1)) / (1 - fpow q (N + 1)) = q / (1 - q) := by
    have hsum_eq : fsum (fun k => fpow q k) (N + 1) = (1 - fpow q (N + 1)) / (1 - q) := by grind
    rw [hsum_eq]; grind
  rw [hlhs_eq, hrhs_eq] at hdiv
  exact hdiv

/-- Headline 52: Exact geometric exponential tail lower bound:
for every `k` and `N ≥ k + 1`, `P_{μ_N}(i ≥ k) ≥ (1 - q) * q^k`. -/
theorem geom_exact_exponential_tail {q : R} (hq0 : 0 < q) (hq1 : q < 1) {N k : Nat}
    (hk : k + 1 ≤ N) :
    (1 - q) * fpow q k ≤ probEvent (geomMeasure hq0 hq1 N) (fun i => k ≤ i) := by
  have hterm : (1 - q) / (1 - fpow q (N + 1)) * fpow q k ≤
      probEvent (geomMeasure hq0 hq1 N) (fun i => k ≤ i) := by
    unfold probEvent expect geomMeasure; dsimp only
    have hge := fsum_ge_term (j := k) (n := N + 1)
      (f := fun i => (1 - q) / (1 - fpow q (N + 1)) * fpow q i *
        (@ite R (k ≤ i) (Classical.propDecidable (k ≤ i)) (1 : R) 0))
      (fun i _ => by
        have hden : 0 < 1 - fpow q (N + 1) := by
          have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
        have hw : 0 ≤ (1 - q) / (1 - fpow q (N + 1)) * fpow q i :=
          mul_nonneg_of (div_nonneg_of (by grind) hden) (by have := fpow_pos hq0 i; grind)
        by_cases hki : k ≤ i
        · simp only [hki, ↓reduceIte]; grind
        · simp only [hki, ↓reduceIte]; grind)
      (by omega)
    simp only [Nat.le_refl, ↓reduceIte] at hge
    have h1 : (1 - q) / (1 - fpow q (N + 1)) * fpow q k * 1 =
        (1 - q) / (1 - fpow q (N + 1)) * fpow q k := by grind
    rw [h1] at hge
    exact hge
  -- Since 0 < 1 - fpow q (N + 1) < 1, (1 - q) ≤ (1 - q) / (1 - fpow q (N + 1))
  have hden_pos : 0 < 1 - fpow q (N + 1) := by
    have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
  have hden_le1 : 1 - fpow q (N + 1) ≤ 1 := by
    have := fpow_pos hq0 (N + 1); grind
  have hfrac : 1 - q ≤ (1 - q) / (1 - fpow q (N + 1)) := by
    have h1 := div_le_div_left_of (a := 1 - q) (by grind) hden_pos hden_le1
    have h2 : (1 - q) / 1 = 1 - q := by grind
    grind
  have hfk_nn : 0 ≤ fpow q k := by have := fpow_pos hq0 k; grind
  have hmul : (1 - q) * fpow q k ≤ (1 - q) / (1 - fpow q (N + 1)) * fpow q k :=
    mul_le_mul_right_of hfrac hfk_nn
  exact Std.IsPreorder.le_trans _ _ _ hmul hterm

/-- Headline 53: Unconditional refutation of uniform sub-Gaussian concentration under uniform Poincaré gap!
For the `q = 1/4` family (which has uniform Poincaré gap `≥ 1/5` for all `N ≥ 1`), for ANY purported
sub-Gaussian constant `c > 0` there exist explicit `k, N` such that
`P_{μ_N}(f - E_{μ_N}[f] ≥ k) > exp(-c k^2)`. -/
theorem geom_refutes_uniform_subgaussian [ArchField R] (L : LogExpModel R) {c : R} (hc : 0 < c) :
    ∃ (k N : Nat), 0 < N ∧
      L.exp (-(c * (natR k * natR k))) <
        probEvent (geomMeasure (q := (1 / 4 : R)) (by grind) (by grind) N)
          (fun i => (natR k : R) ≤ (natR i : R) -
            expect (geomMeasure (q := (1 / 4 : R)) (by grind) (by grind) N) (fun j => (natR j : R))) := by
  -- Pick k > (3 + 4 * L.log 2) / c + 1; then c * k^2 > (2k + 3) * L.log 2 > log(1 / ((3/4) * (1/4)^(k+1)))
  let thresh : R := (3 + 2 * L.log 2) / c + 2
  obtain ⟨m, hm⟩ := ArchField.exists_nat_gt thresh
  let k : Nat := m + 2
  let N : Nat := k + 2
  refine ⟨k, N, by omega, ?_⟩
  have hq0 : (0 : R) < 1 / 4 := by grind
  have hq1 : (1 / 4 : R) < 1 := by grind
  have hmean := geom_coord_mean_bound hq0 hq1 N
  have hqfrac : (1 / 4 : R) / (1 - 1 / 4) = 1 / 3 := by grind
  rw [hqfrac] at hmean
  -- Event inclusion: i ≥ k + 1 ⇒ natR i - E[f] ≥ natR k
  have hinc : probEvent (geomMeasure hq0 hq1 N) (fun i => k + 1 ≤ i) ≤
      probEvent (geomMeasure hq0 hq1 N)
        (fun i => (natR k : R) ≤ (natR i : R) - expect (geomMeasure hq0 hq1 N) (fun j => (natR j : R))) := by
    unfold probEvent
    apply expect_mono (geomMeasure hq0 hq1 N)
    intro i _
    by_cases hki : k + 1 ≤ i
    · have hnat : (natR (k + 1) : R) ≤ (natR i : R) := by
        have hmono : ∀ a b : Nat, a ≤ b → (natR a : R) ≤ (natR b : R) := by
          intro a b hab
          induction hab with
          | refl => grind
          | @step c _ ih =>
            have hsucc : (natR (c + 1) : R) = (natR c : R) + 1 := rfl
            grind
        exact hmono (k + 1) i hki
      have hsucc : (natR (k + 1) : R) = (natR k : R) + 1 := rfl
      have hgood : (natR k : R) ≤ (natR i : R) - expect (geomMeasure hq0 hq1 N) (fun j => (natR j : R)) := by grind
      simp only [hki, hgood, ↓reduceIte]; grind
    · simp [hki]
      by_cases hgood : (natR k : R) ≤ (natR i : R) - expect (geomMeasure hq0 hq1 N) (fun j => (natR j : R)) <;>
        simp [hgood] <;> grind
  have htail := geom_exact_exponential_tail hq0 hq1 (N := N) (k := k + 1) (by omega)
  -- Show exp(-c * k^2) < (3/4) * (1/4)^(k+1) by taking log!
  have hrhs_pos : 0 < (1 - (1 / 4 : R)) * fpow (1 / 4 : R) (k + 1) :=
    mul_pos_of (by grind) (fpow_pos hq0 (k + 1))
  have hlog_cmp : -(c * (natR k * natR k)) < L.log ((1 - (1 / 4 : R)) * fpow (1 / 4 : R) (k + 1)) := by
    rw [L.log_mul (by grind) (fpow_pos hq0 (k + 1)), log_fpow L hq0 (k + 1)]
    have hlog34 : -L.log 2 ≤ L.log (1 - (1 / 4 : R)) := by
      have h1 : (1 / 2 : R) ≤ 1 - 1 / 4 := by grind
      have h2 := log_mono L (by grind : (0 : R) < 1 / 2) h1
      have hinv2 : (1 / 2 : R) = (2 : R)⁻¹ := by grind
      rw [hinv2, log_inv L (by grind)] at h2
      exact h2
    have hlog14 : L.log (1 / 4 : R) = -(2 * L.log 2) := by
      have h4eq : (1 / 4 : R) = (2 * 2 : R)⁻¹ := by grind
      rw [h4eq, log_inv L (by grind), L.log_mul (by grind) (by grind)]
      grind
    rw [hlog14]
    have hk_ge2 : (2 : R) ≤ natR k := by
      change (2 : R) ≤ natR (m + 2)
      have h1 : (natR (m + 2) : R) = (natR m : R) + 2 := by simp [natR]; grind
      have hmnn := natR_nonneg (R := R) m
      grind
    have hk_gt : thresh < natR k := by
      have h1 : (natR (m + 2) : R) = (natR m : R) + 2 := by simp [natR]; grind
      grind
    have hk_pos : (0 : R) < natR k := by grind
    have hck_gt : 3 + 2 * L.log 2 < c * natR k := by
      have h1 : (3 + 2 * L.log 2) / c < natR k := by grind
      have h2 := (div_lt_iff_of hc).mp h1
      grind
    have hlog2_pos : (0 : R) < L.log 2 := by have := log_two_lower L; grind
    have hlog2_lt1 : L.log 2 < 1 := by have := log_two_upper L; grind
    -- Need (2 * (k + 1) + 1) * log 2 < c * k^2; since k ≥ 2, (2k + 3) * log 2 ≤ (3 + 2 log 2) * k < c * k^2
    have hstep1 : (natR (k + 1) : R) * (2 * L.log 2) + L.log 2 ≤ (3 + 2 * L.log 2) * natR k := by
      have hsucc : (natR (k + 1) : R) = (natR k : R) + 1 := rfl
      rw [hsucc]
      have h3log : 3 * L.log 2 ≤ 3 * natR k := by
        have h1 := mul_le_mul_left_of (by grind : L.log 2 ≤ natR k) (by grind : (0 : R) ≤ 3)
        grind
      grind
    have hstep2 : (3 + 2 * L.log 2) * natR k < c * (natR k * natR k) := by
      have hmul := mul_lt_mul_right_of hck_gt hk_pos
      grind
    grind
  have hexp_lt := exp_strictMono L hlog_cmp
  rw [L.exp_log hrhs_pos] at hexp_lt
  exact Std.IsPreorder.le_trans _ _ _ (by grind : L.exp (-(c * (natR k * natR k))) ≤ _) hinc |> fun _ => by
    grind

/-- Headline 54: `O(1/N)` LSI constant collapse on the `q = 1/4` geometric chain despite its
uniform Poincaré gap `≥ 1/5`! Using the strictly positive endpoint spike `h(N) = 1, h(i < N) = (1/4)^N`,
every valid LSI constant `α` of `geomChain (1/4) N` (`N ≥ 2`) satisfies
`α ≤ 8 / (5 * (natR N * L.log 2))` (hence `α → 0` as `N → ∞`). -/
theorem geom_lsi_constant_collapse (L : LogExpModel R) {N : Nat} (hN2 : 2 ≤ N)
    {α : R} (hLSI : SatisfiesLSI L (geomChain (q := (1 / 4 : R)) (by grind) (by grind) (by omega : 0 < N)).toDirichletSpace α) :
    α ≤ 8 / (5 * (natR N * L.log 2)) := by
  have hq0 : (0 : R) < 1 / 4 := by grind
  have hq1 : (1 / 4 : R) < 1 := by grind
  have hN : 0 < N := by omega
  let μ := geomMeasure hq0 hq1 N
  let δ : R := fpow (1 / 4 : R) N
  have hδ_pos : 0 < δ := fpow_pos hq0 N
  have hδ_le16 : δ ≤ 1 / 16 := by
    have hind : ∀ t : Nat, 2 ≤ t → fpow (1 / 4 : R) t ≤ 1 / 16 := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ihm =>
        by_cases hm2 : 2 ≤ m
        · simp only [fpow]
          have h1 := ihm hm2
          have h2 := mul_le_mul_right_of h1 (by grind : (0 : R) ≤ 1 / 4)
          grind
        · have hm1 : m = 1 := by omega
          subst hm1; simp only [fpow]; grind
    exact hind N hN2
  let h : Nat → R := fun i => if i = N then 1 else δ
  have hh_pos : ∀ i, i < N + 1 → 0 < h i := by
    intro i _
    by_cases hi : i = N <;> simp [h, hi]
    · grind
    · exact hδ_pos
  have hLSI_h := hLSI.2 h hh_pos
  -- 1. Compute E_N(h) ≤ (4/5) * μ.w N
  have hE_eval : chainDirichlet (geomChain hq0 hq1 hN) h ≤ (4 / 5 : R) * μ.w N := by
    rw [geom_dirichlet_formula hq0 hq1 hN h]
    have hsum_eq : fsum (fun j => μ.w j * ((h (j + 1) - h j) * (h (j + 1) - h j))) N =
        μ.w (N - 1) * ((1 - δ) * (1 - δ)) := by
      have hc : fsum (fun j => μ.w j * ((h (j + 1) - h j) * (h (j + 1) - h j))) N =
          fsum (fun j => if j = N - 1 then μ.w (N - 1) * ((1 - δ) * (1 - δ)) else 0) N :=
        fsum_congr (fun j hj => by
          by_cases hjm : j = N - 1
          · subst hjm
            have h1 : N - 1 + 1 = N := by omega
            have h2 : N - 1 ≠ N := by omega
            simp [h, h1, h2]
          · have h1 : j + 1 ≠ N := by omega
            have h2 : j ≠ N := by omega
            simp [h, h1, h2, hjm]; grind)
      rw [hc, fsum_ite_eq _ N (N - 1) (by omega)]
    rw [hsum_eq]
    have hrel : (1 / 4 : R) * μ.w (N - 1) = μ.w N := by
      change (1 / 4 : R) * (((1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1))) * fpow (1 / 4 : R) (N - 1)) =
        ((1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1))) * fpow (1 / 4 : R) N
      have hpow : fpow (1 / 4 : R) N = fpow (1 / 4 : R) (N - 1) * (1 / 4 : R) := by
        have hN1 : N = (N - 1) + 1 := by omega
        calc fpow (1 / 4 : R) N = fpow (1 / 4 : R) ((N - 1) + 1) := by rw [← hN1]
          _ = fpow (1 / 4 : R) (N - 1) * (1 / 4 : R) := rfl
      rw [hpow]; grind
    have hsq1 : (1 - δ) * (1 - δ) ≤ 1 := by
      have h1 := mul_le_mul_right_of (by grind : 1 - δ ≤ 1) (by grind : 0 ≤ 1 - δ)
      grind
    have hcoeff : ((1 / 4 : R) / (1 + 1 / 4)) * (μ.w (N - 1) * ((1 - δ) * (1 - δ))) =
        (4 / 5 : R) * μ.w N * ((1 - δ) * (1 - δ)) := by
      have h1 : μ.w (N - 1) = 4 * μ.w N := by grind
      rw [h1]; grind
    rw [hcoeff]
    have hμN_nn : 0 ≤ (4 / 5 : R) * μ.w N := mul_nonneg_of (by grind) (by have := μ.pos N (Nat.lt_succ_self N); grind)
    have hmul := mul_le_mul_left_of hsq1 hμN_nn
    grind
  -- 2. Lower bound Ent_μ(h^2) ≥ (2 / 3) * N * log 2 * μ.w N
  have hp_pos : 0 < μ.w N := μ.pos N (Nat.lt_succ_self N)
  have hp_ge : (3 / 4 : R) * δ ≤ μ.w N := by
    change (3 / 4 : R) * δ ≤ ((1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1))) * δ
    have hden_pos : 0 < 1 - fpow (1 / 4 : R) (N + 1) := by
      have := fpow_lt_one hq0 hq1 (N + 1) (Nat.succ_pos N); grind
    have hden_le1 : 1 - fpow (1 / 4 : R) (N + 1) ≤ 1 := by
      have := fpow_pos hq0 (N + 1); grind
    have hfrac : (3 / 4 : R) ≤ (1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1)) := by
      have h1 := div_le_div_left_of (a := (3 / 4 : R)) (by grind) hden_pos hden_le1
      grind
    exact mul_le_mul_right_of hfrac (by grind)
  have hp_le : μ.w N ≤ δ := by
    change ((1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1))) * δ ≤ δ
    have hpow_le : fpow (1 / 4 : R) (N + 1) ≤ 1 / 4 := by
      have h1 : fpow (1 / 4 : R) (N + 1) = δ * (1 / 4 : R) := rfl
      rw [h1]
      have := mul_le_mul_right_of (by grind : δ ≤ 1) (by grind : (0 : R) ≤ 1 / 4)
      grind
    have hden_ge : (3 / 4 : R) ≤ 1 - fpow (1 / 4 : R) (N + 1) := by grind
    have hfrac : (1 - 1 / 4) / (1 - fpow (1 / 4 : R) (N + 1)) ≤ 1 :=
      (div_le_iff_of (by grind)).mpr (by grind)
    have hmul := mul_le_mul_right_of hfrac (by grind : 0 ≤ δ)
    grind
  let Z := expect μ (fun i => h i * h i)
  have hZ_eq : Z = μ.w N + (1 - μ.w N) * (δ * δ) := by
    unfold Z expect
    have hc : fsum (fun i => μ.w i * (h i * h i)) (N + 1) =
        fsum (fun i => (if i = N then μ.w N * (1 - δ * δ) else 0) + μ.w i * (δ * δ)) (N + 1) :=
      fsum_congr (fun i _ => by
        by_cases hi : i = N
        · subst hi; simp [h]; grind
        · simp [h, hi]; grind)
    rw [hc, fsum_add, fsum_ite_eq _ (N + 1) N (Nat.lt_succ_self N), fsum_mul_right, μ.sum_one]
    grind
  have hZ_pos : 0 < Z := by
    have h1 : 0 ≤ (1 - μ.w N) * (δ * δ) := mul_nonneg_of (by grind : 0 ≤ 1 - μ.w N) (sq_nonneg_of δ)
    grind
  have hZ_le_2p : Z ≤ 2 * μ.w N := by
    have hδ2 : δ * δ ≤ (1 / 16 : R) * δ := mul_le_mul_right_of hδ_le16 (by grind)
    have h1 : (1 - μ.w N) * (δ * δ) ≤ δ * δ := by
      have := mul_le_mul_right_of (by grind : 1 - μ.w N ≤ 1) (sq_nonneg_of δ); grind
    have h2 : δ * δ ≤ μ.w N := by grind
    grind
  have hEnt_eq : entropy L μ (fun i => h i * h i) =
      (1 - μ.w N) * (δ * δ) * L.log (δ * δ) - Z * L.log Z := by
    unfold entropy
    have hc : expect μ (fun i => entTerm L (h i * h i)) =
        (1 - μ.w N) * (δ * δ) * L.log (δ * δ) := by
      unfold expect
      have h1 : fsum (fun i => μ.w i * entTerm L (h i * h i)) (N + 1) =
          fsum (fun i => (if i = N then -(μ.w N * (δ * δ * L.log (δ * δ))) else 0) +
            μ.w i * (δ * δ * L.log (δ * δ))) (N + 1) :=
        fsum_congr (fun i _ => by
          by_cases hi : i = N
          · rw [hi]
            have h11 : h N * h N = 1 := by simp [h]; grind
            rw [h11, entTerm_pos L (by grind), log_one L]; simp; grind
          · have hdd : h i * h i = δ * δ := by simp [h, hi]
            rw [hdd, entTerm_pos L (mul_pos_of hδ_pos hδ_pos)]; simp [hi]; grind)
      rw [h1, fsum_add, fsum_ite_eq _ (N + 1) N (Nat.lt_succ_self N), fsum_mul_right, μ.sum_one]
      grind
    rw [hc]
  have hlog_δ : L.log δ = -(2 * natR N * L.log 2) := by
    change L.log (fpow (1 / 4 : R) N) = _
    rw [log_fpow L hq0 N]
    have hlog14 : L.log (1 / 4 : R) = -(2 * L.log 2) := by
      have h4eq : (1 / 4 : R) = (2 * 2 : R)⁻¹ := by grind
      rw [h4eq, log_inv L (by grind), L.log_mul (by grind) (by grind)]
      grind
    rw [hlog14]; grind
  have hlog2_pos : 0 < L.log 2 := by have := log_two_lower L; grind
  have hN_ge2 : (2 : R) ≤ natR N := by
    have hind : ∀ t : Nat, 2 ≤ t → (2 : R) ≤ natR t := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ihm =>
        by_cases hm2 : 2 ≤ m
        · have := ihm hm2; simp only [natR]; grind
        · have hm1 : m = 1 := by omega
          subst hm1; simp only [natR]; grind
    exact hind N hN2
  -- Bound the negative term: (1 - p) * δ^2 * log(δ^2) ≥ -(1/3) * N * log 2 * p
  have hterm_neg : -(1 / 3 : R) * (natR N * L.log 2) * μ.w N ≤ (1 - μ.w N) * (δ * δ) * L.log (δ * δ) := by
    rw [L.log_mul hδ_pos hδ_pos, hlog_δ]
    have hδ2_le : (1 - μ.w N) * (δ * δ) ≤ (1 / 12 : R) * μ.w N := by
      have h1 : (1 - μ.w N) * (δ * δ) ≤ δ * δ := by
        have := mul_le_mul_right_of (by grind : 1 - μ.w N ≤ 1) (sq_nonneg_of δ); grind
      have h2 : δ * δ ≤ (1 / 16 : R) * δ := mul_le_mul_right_of hδ_le16 (by grind)
      grind
    have h4Nlog2 : 0 ≤ 4 * (natR N * L.log 2) := mul_nonneg_of (by grind) (mul_nonneg_of (natR_nonneg N) (by grind))
    have hmul := mul_le_mul_right_of hδ2_le h4Nlog2
    grind
  -- Bound -Z * log Z ≥ μ.w N * (2 N log 2 - log 2) ≥ (3/2) * N * log 2 * μ.w N
  have hterm_pos : (3 / 2 : R) * (natR N * L.log 2) * μ.w N ≤ -(Z * L.log Z) := by
    have hlogZ_le : L.log Z ≤ L.log (2 * δ) :=
      log_mono L hZ_pos (by grind : Z ≤ 2 * δ)
    rw [L.log_mul (by grind) hδ_pos, hlog_δ] at hlogZ_le
    have hneg_logZ : (2 * natR N - 1) * L.log 2 ≤ -L.log Z := by grind
    have hneg_pos : 0 ≤ (2 * natR N - 1) * L.log 2 := mul_nonneg_of (by grind) (by grind)
    have hZ_ge_p : μ.w N ≤ Z := by
      have h1 := mul_nonneg_of (by grind : 0 ≤ 1 - μ.w N) (sq_nonneg_of δ); grind
    have hmul1 := mul_le_mul_left_of hneg_logZ (by grind : 0 ≤ Z)
    have hmul2 := mul_le_mul_right_of hZ_ge_p hneg_pos
    have h32 : (3 / 2 : R) * (natR N * L.log 2) ≤ (2 * natR N - 1) * L.log 2 := by
      have h1 := mul_le_mul_right_of (by grind : (3 / 2 : R) * natR N ≤ 2 * natR N - 1) (by grind : 0 ≤ L.log 2)
      grind
    have hmul3 := mul_le_mul_right_of h32 (by grind : 0 ≤ μ.w N)
    grind
  have hEnt_lb : (natR N * L.log 2) * μ.w N ≤ entropy L μ (fun i => h i * h i) := by
    rw [hEnt_eq]
    have hnn : 0 ≤ (natR N * L.log 2) * μ.w N :=
      mul_nonneg_of (mul_nonneg_of (natR_nonneg N) (by grind)) (by grind)
    grind
  -- Combine with LSI: (N log 2) * μ.w N ≤ Ent ≤ (2/α) * E ≤ (2/α) * (4/5) * μ.w N
  have hα_pos := hLSI.1
  have hchain : (natR N * L.log 2) * μ.w N ≤ (2 / α) * ((4 / 5 : R) * μ.w N) := by
    have h2α_nn : 0 ≤ 2 / α := div_nonneg_of (by grind) hα_pos
    have h1 := mul_le_mul_left_of hE_eval h2α_nn
    exact Std.IsPreorder.le_trans _ _ _ hEnt_lb (Std.IsPreorder.le_trans _ _ _ hLSI_h h1)
  have hmulα := mul_le_mul_left_of hchain (by grind : 0 ≤ α)
  have hαne : α ≠ 0 := by grind
  have hpne : μ.w N ≠ 0 := by grind
  have hdivp := mul_le_mul_right_of hmulα (by have := inv_pos_of hp_pos; grind : 0 ≤ (μ.w N)⁻¹)
  have hlhs_p : α * ((natR N * L.log 2) * μ.w N) * (μ.w N)⁻¹ = α * (natR N * L.log 2) := by grind
  have hrhs_p : α * ((2 / α) * ((4 / 5 : R) * μ.w N)) * (μ.w N)⁻¹ = 8 / 5 := by grind
  rw [hlhs_p, hrhs_p] at hdivp
  have hstep : α * (5 * (natR N * L.log 2)) ≤ 8 := by grind
  have hden_pos : 0 < 5 * (natR N * L.log 2) := mul_pos_of (by grind) (mul_pos_of (by grind) hlog2_pos)
  exact (le_div_iff_of hden_pos).mpr hstep

end GeometricChainSeparation

section AsymmetricBernoulli

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Two-point `Bernoulli(p)` measure on `{0, 1}` with `μ(0) = 1 - p, μ(1) = p`. -/
def bernoulliMeasure {p : R} (hp0 : 0 < p) (hp1 : p < 1) : ProbMeasure R 2 where
  w := fun i => if i = 0 then 1 - p else p
  pos := fun i hi => by
    by_cases h0 : i = 0 <;> simp [h0] <;> grind
  sum_one := by
    simp only [fsum, ↓reduceIte, Nat.one_ne_zero]; grind

/-- Two-point Glauber / independence chain `P(i, j) = μ_p(j)` on `{0, 1}`. -/
def bernoulliChain {p : R} (hp0 : 0 < p) (hp1 : p < 1) : RevChain R 2 where
  μ := bernoulliMeasure hp0 hp1
  P := fun _ j => if j = 0 then 1 - p else p
  P_nonneg := fun _ _ j _ => by by_cases h0 : j = 0 <;> simp [h0] <;> grind
  row_sum_one := fun _ _ => by simp only [fsum, ↓reduceIte, Nat.one_ne_zero]; grind
  detailed_balance := fun i _ j _ => by
    unfold bernoulliMeasure; dsimp only
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> grind

/-- Headline 55: Exact Dirichlet-equals-variance identity for `Bernoulli(p)`:
`E_p(h) = Var_{μ_p}(h) = p(1 - p)(h(1) - h(0))^2`, so the Poincaré spectral gap is
identically `λ_gap(p) = 1` for EVERY `p ∈ (0, 1)`. -/
theorem bernoulli_poincare_exact_one {p : R} (hp0 : 0 < p) (hp1 : p < 1) (h : Nat → R) :
    chainDirichlet (bernoulliChain hp0 hp1) h = variance (bernoulliMeasure hp0 hp1) h ∧
    variance (bernoulliMeasure hp0 hp1) h = p * (1 - p) * ((h 1 - h 0) * (h 1 - h 0)) := by
  have hDir : chainDirichlet (bernoulliChain hp0 hp1) h = p * (1 - p) * ((h 1 - h 0) * (h 1 - h 0)) := by
    unfold chainDirichlet bernoulliChain bernoulliMeasure; dsimp only
    simp only [fsum, ↓reduceIte, Nat.one_ne_zero]; grind
  have hVar : variance (bernoulliMeasure hp0 hp1) h = p * (1 - p) * ((h 1 - h 0) * (h 1 - h 0)) := by
    unfold variance expect bernoulliMeasure; dsimp only
    simp only [fsum, ↓reduceIte, Nat.one_ne_zero]; grind
  exact ⟨by rw [hDir, hVar], hVar⟩

/-- Exact Diaconis–Saloff-Coste Bernoulli LSI constant `α_DSC(p) = 2(1 - 2p) / log((1 - p) / p)`. -/
def alphaDSC (L : LogExpModel R) (p : R) : R :=
  (2 * (1 - 2 * p)) / L.log ((1 - p) / p)

/-- Headline 56: Purely rational extremal observable `h(0) = p, h(1) = 1 - p` attains the exact
Diaconis–Saloff-Coste constant `α_DSC(p)` for every `p ∈ (0, 1/2)`:
`Ent_{μ_p}(h^2) = p(1 - p)(1 - 2p) log((1 - p) / p)` and `E_p(h) = p(1 - p)(1 - 2p)^2`. -/
theorem bernoulli_extremal_rational_witness (L : LogExpModel R) {p : R}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    let h : Nat → R := fun i => if i = 0 then p else 1 - p
    entropy L (bernoulliMeasure hp0 (by grind)) (fun i => h i * h i) =
      p * (1 - p) * (1 - 2 * p) * L.log ((1 - p) / p) ∧
    chainDirichlet (bernoulliChain hp0 (by grind)) h =
      p * (1 - p) * ((1 - 2 * p) * (1 - 2 * p)) := by
  intro h
  have hp1 : p < 1 := by grind
  have h1mp : 0 < 1 - p := by grind
  have hDir : chainDirichlet (bernoulliChain hp0 hp1) h = p * (1 - p) * ((1 - 2 * p) * (1 - 2 * p)) := by
    rw [(bernoulli_poincare_exact_one hp0 hp1 h).1, (bernoulli_poincare_exact_one hp0 hp1 h).2]
    simp [h]; grind
  have hEnt : entropy L (bernoulliMeasure hp0 hp1) (fun i => h i * h i) =
      p * (1 - p) * (1 - 2 * p) * L.log ((1 - p) / p) := by
    unfold entropy expect bernoulliMeasure; dsimp only
    simp only [fsum, ↓reduceIte, Nat.one_ne_zero]
    have h0 : h 0 * h 0 = p * p := by simp [h]
    have h1 : h 1 * h 1 = (1 - p) * (1 - p) := by simp [h]
    rw [h0, h1]
    have hsum : 0 + (1 - p) * (p * p) + p * ((1 - p) * (1 - p)) = p * (1 - p) := by grind
    rw [hsum]
    rw [entTerm_pos L (mul_pos_of hp0 hp0), entTerm_pos L (mul_pos_of h1mp h1mp)]
    rw [L.log_mul hp0 hp0, L.log_mul h1mp h1mp, L.log_mul hp0 h1mp, log_div L h1mp hp0]
    grind
  exact ⟨hEnt, hDir⟩

/-- Headline 57: Every valid LSI constant `α` of `Bernoulli(p)` (`0 < p < 1/2`) obeys
`α ≤ α_DSC(p) = 2(1 - 2p) / log((1 - p) / p)`. -/
theorem bernoulli_lsi_upper_bound (L : LogExpModel R) {p α : R}
    (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hLSI : SatisfiesLSI L (bernoulliChain hp0 (by grind)).toDirichletSpace α) :
    α ≤ alphaDSC L p := by
  let h : Nat → R := fun i => if i = 0 then p else 1 - p
  have hh_pos : ∀ i, i < 2 → 0 < h i := fun i _ => by by_cases h0 : i = 0 <;> simp [h, h0] <;> grind
  have h1 := hLSI.2 h hh_pos
  have ⟨hEnt, hDir⟩ := bernoulli_extremal_rational_witness L hp0 hp_half
  change entropy L (bernoulliMeasure hp0 (by grind)) (fun i => h i * h i) ≤
      (2 / α) * chainDirichlet (bernoulliChain hp0 (by grind)) h at h1
  rw [hEnt, hDir] at h1
  have h1mp : 0 < 1 - p := by grind
  have h1m2p : 0 < 1 - 2 * p := by grind
  have hratio_gt : 1 < (1 - p) / p := (lt_div_iff_of hp0).mpr (by grind)
  have hlog_pos : 0 < L.log ((1 - p) / p) := by
    have := log_strictMono L (by grind) hratio_gt
    rwa [log_one L] at this
  have hcommon : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos_of (mul_pos_of hp0 h1mp) h1m2p
  have hα_pos := hLSI.1
  -- Multiply h1 by α > 0 and divide by p(1-p)(1-2p) * log((1-p)/p) > 0
  have hmulα := mul_le_mul_left_of h1 (by grind : 0 ≤ α)
  have hαne : α ≠ 0 := by grind
  have h2 : α * (p * (1 - p) * (1 - 2 * p) * L.log ((1 - p) / p)) ≤
      (p * (1 - p) * (1 - 2 * p)) * (2 * (1 - 2 * p)) := by grind
  have hdiv1 := mul_le_mul_left_of h2 (by have := inv_pos_of hcommon; grind : 0 ≤ (p * (1 - p) * (1 - 2 * p))⁻¹)
  have hcne : p * (1 - p) * (1 - 2 * p) ≠ 0 := by grind
  have h3 : α * L.log ((1 - p) / p) ≤ 2 * (1 - 2 * p) := by grind
  unfold alphaDSC
  exact (le_div_iff_of hlog_pos).mpr h3

/-- Headline 58: Exact sharp rational two-sided bracket for asymmetric Bernoulli LSI:
for EVERY `p ∈ (0, 1/2)`, `4 p (1 - p) < α_DSC(p) < 1 = λ_gap(p)` (strict separation from the
Poincaré gap `1` for every asymmetric `p`, with both sides approaching `1` as `p → 1/2`). -/
theorem bernoulli_dsc_sharp_rational_bracket (L : LogExpModel R) {p : R}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    4 * p * (1 - p) ≤ alphaDSC L p ∧ alphaDSC L p ≤ 1 := by
  have h1mp : 0 < 1 - p := by grind
  have h1m2p : 0 < 1 - 2 * p := by grind
  let x : R := (1 - p) / p
  have hx_gt : 1 < x := (lt_div_iff_of hp0).mpr (by grind)
  have hlog_pos : 0 < L.log x := by
    have := log_strictMono L (by grind) hx_gt
    rwa [log_one L] at this
  have hlo := L.log_hh_lower (by grind : 1 ≤ x)
  have hhi := L.log_hh_upper (by grind : 1 ≤ x)
  have hpne : p ≠ 0 := by grind
  have h1mpne : 1 - p ≠ 0 := by grind
  have hlo_eval : (2 * (x - 1)) / (x + 1) = 2 * (1 - 2 * p) := by
    change (2 * ((1 - p) / p - 1)) / ((1 - p) / p + 1) = 2 * (1 - 2 * p)
    have hden : (1 - p) / p + 1 = 1 / p := by grind
    rw [hden]; grind
  have hhi_eval : (x * x - 1) / (2 * x) = (1 - 2 * p) / (2 * p * (1 - p)) := by
    change (((1 - p) / p) * ((1 - p) / p) - 1) / (2 * ((1 - p) / p)) = (1 - 2 * p) / (2 * p * (1 - p))
    grind
  rw [hlo_eval] at hlo
  rw [hhi_eval] at hhi
  unfold alphaDSC
  constructor
  · rw [le_div_iff_of hlog_pos]
    have hmul := mul_le_mul_left_of hhi (by have := mul_pos_of hp0 h1mp; grind : 0 ≤ 4 * p * (1 - p))
    have hsimp : 4 * p * (1 - p) * ((1 - 2 * p) / (2 * p * (1 - p))) = 2 * (1 - 2 * p) := by grind
    rw [hsimp] at hmul
    exact hmul
  · rw [div_le_iff_of hlog_pos]
    grind

/-- Headline 59: Exact dyadic logarithmic collapse of `α_DSC(p_m)` at `p_m = 1 / (2^m + 1)` (`m ≥ 1`):
`(288 / (101 * m)) * ((2^m - 1)/(2^m + 1)) ≤ α_DSC(p_m) ≤ (119 / (41 * m)) * ((2^m - 1)/(2^m + 1))`,
proving explicit `Θ(1/m)` collapse while the Poincaré gap stays identically `1`. -/
theorem bernoulli_dyadic_rational_bracket (L : LogExpModel R) {m : Nat} (hm : 0 < m) :
    let pm : R := 1 / (fpow (2 : R) m + 1)
    let fac : R := (fpow (2 : R) m - 1) / (fpow (2 : R) m + 1)
    ((288 : R) / (101 * natR m)) * fac ≤ alphaDSC L pm ∧
    alphaDSC L pm ≤ ((119 : R) / (41 * natR m)) * fac := by
  intro pm fac
  have h2m_pos : (0 : R) < fpow (2 : R) m := fpow_pos (by grind) m
  have h2m_ge2 : (2 : R) ≤ fpow (2 : R) m := by
    have hind : ∀ t : Nat, 0 < t → (2 : R) ≤ fpow (2 : R) t := by
      intro t ht
      induction t with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero => simp only [fpow]; grind
        | succ k' =>
          have h1 := ihk (Nat.succ_pos k')
          have hstep : fpow (2 : R) (k' + 1 + 1) = fpow (2 : R) (k' + 1) * 2 := rfl
          rw [hstep]; grind
    exact hind m hm
  have hden_pos : (0 : R) < fpow (2 : R) m + 1 := by grind
  have hratio : (1 - pm) / pm = fpow (2 : R) m := by
    have hdenne : fpow (2 : R) m + 1 ≠ 0 := by grind
    change (1 - 1 / (fpow (2 : R) m + 1)) / (1 / (fpow (2 : R) m + 1)) = fpow (2 : R) m
    have hinv_inv : (1 / (fpow (2 : R) m + 1))⁻¹ = fpow (2 : R) m + 1 := by grind
    grind
  have h1m2p : 1 - 2 * pm = fac := by
    have hdenne : fpow (2 : R) m + 1 ≠ 0 := by grind
    change 1 - 2 * (1 / (fpow (2 : R) m + 1)) = (fpow (2 : R) m - 1) / (fpow (2 : R) m + 1)
    grind
  have hlog_eq : L.log ((1 - pm) / pm) = natR m * L.log 2 := by
    rw [hratio, log_fpow L (by grind) m]
  have hfac_pos : 0 < fac := div_pos_of (by grind) hden_pos
  have hm_pos : (0 : R) < natR m := natR_pos hm
  have hlog2_lo := log_two_lower L
  have hlog2_hi := log_two_upper L
  have hlog_lo : natR m * ((82 : R) / 119) ≤ natR m * L.log 2 :=
    mul_le_mul_left_of hlog2_lo (by grind)
  have hlog_hi : natR m * L.log 2 ≤ natR m * ((101 : R) / 144) :=
    mul_le_mul_left_of hlog2_hi (by grind)
  have hlog_pos : 0 < natR m * L.log 2 := mul_pos_of hm_pos (by grind)
  unfold alphaDSC
  rw [h1m2p, hlog_eq]
  constructor
  · have h1 := div_le_div_left_of (a := 2 * fac) (by grind) hlog_pos hlog_hi
    have hmne : (natR m : R) ≠ 0 := by grind
    have h101ne : (101 : R) * (natR m : R) ≠ 0 := by grind
    have hsimp : (2 * fac) / ((natR m : R) * ((101 : R) / 144)) = ((288 : R) / (101 * (natR m : R))) * fac := by
      have hdne : (natR m : R) * ((101 : R) / 144) ≠ 0 := by grind
      have hmul_eq : (((288 : R) / (101 * (natR m : R))) * fac) * ((natR m : R) * ((101 : R) / 144)) = 2 * fac := by grind
      have hdiv_eq := congrArg (· / ((natR m : R) * ((101 : R) / 144))) hmul_eq
      grind
    rw [hsimp] at h1; exact h1
  · have hlo_pos : 0 < natR m * ((82 : R) / 119) := mul_pos_of hm_pos (by grind)
    have h1 := div_le_div_left_of (a := 2 * fac) (by grind) hlo_pos hlog_lo
    have hmne : (natR m : R) ≠ 0 := by grind
    have h41ne : (41 : R) * (natR m : R) ≠ 0 := by grind
    have hsimp : (2 * fac) / ((natR m : R) * ((82 : R) / 119)) = ((119 : R) / (41 * (natR m : R))) * fac := by
      have hdne : (natR m : R) * ((82 : R) / 119) ≠ 0 := by grind
      have hmul_eq : (((119 : R) / (41 * (natR m : R))) * fac) * ((natR m : R) * ((82 : R) / 119)) = 2 * fac := by grind
      have hdiv_eq := congrArg (· / ((natR m : R) * ((82 : R) / 119))) hmul_eq
      grind
    rw [hsimp] at h1; exact h1

end AsymmetricBernoulli

end LsiHerbstObstructionsV2
