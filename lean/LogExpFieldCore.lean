/-!
# LogExpFieldCore

Standalone zero-Mathlib core for `ARR-2026-3TG8KQ8WTF9M4SP7` (Version 2):
1. Uses Lean 4.36.0 core ordered-field classes (`Lean.Grind.Field`, `Std.LawfulOrderLT`,
   `Std.IsLinearOrder`, `Lean.Grind.OrderedRing`) plus a 1-field `ArchField` class
   (canonically inhabited by core `Rat` and by `ℝ`).
2. Defines a zero-axiom `LogExpModel R` structure encoding the 3 elementary logarithm laws
   (`log_mul`, and the Hermite–Hadamard midpoint/trapezoid integral bounds for
   `ln x = ∫_1^x dt/t` on `x ≥ 1`) together with the exponential inverse laws.
3. Proves 16 audited core theorems: derived log/exp laws, exact finite-sum algebra
   and Fubini interchange, the zero-calculus discrete Herbst secant inequality
   `(exp a - exp b)^2 ≤ (a - b)^2 / 2 * (exp (2a) + exp (2b))`, the quadratic
   relative-entropy lower bound `(1+u) log(1+u) - u ≥ u^2 / (2 + M)`, and the
   exact rational brackets `82/119 ≤ log 2 ≤ 101/144`.
-/

namespace LsiHerbstObstructionsV2

/-- Canonical embedding of `Nat` into any `Lean.Grind.Field R`. -/
def natR {R : Type} [Lean.Grind.Field R] : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

theorem natR_rat (n : Nat) : (natR n : Rat) = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natR, ih]
    exact (Rat.natCast_add k 1).symm

/-- Archimedean property on a core ordered field `R` (canonically satisfied by `Rat` and `ℝ`). -/
class ArchField (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] : Prop where
  exists_nat_gt : ∀ x : R, ∃ n : Nat, x < natR n

/-- Concrete inhabitation of `ArchField` by core `Rat`. -/
instance : ArchField Rat where
  exists_nat_gt x := by
    refine ⟨x.ceil.toNat + 1, ?_⟩
    rw [natR_rat]
    have h1 : x ≤ (x.ceil : Rat) := Rat.le_ceil
    have h2 : x.ceil ≤ ((x.ceil.toNat : Nat) : Int) := Int.self_le_toNat x.ceil
    have h3 : (x.ceil : Rat) ≤ (((x.ceil.toNat : Nat) : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr h2
    have h4 : (((x.ceil.toNat : Nat) : Int) : Rat) = ((x.ceil.toNat : Nat) : Rat) :=
      Rat.intCast_natCast x.ceil.toNat
    have h5 : ((x.ceil.toNat + 1 : Nat) : Rat) = ((x.ceil.toNat : Nat) : Rat) + 1 :=
      Rat.natCast_add x.ceil.toNat 1
    grind

section RingSumUtils

variable {R : Type} [Lean.Grind.Field R]

/-- Natural power `x^k` over a field `R`. -/
def fpow (x : R) : Nat → R
  | 0 => 1
  | k + 1 => fpow x k * x

theorem fpow_add (x : R) (m n : Nat) : fpow x (m + n) = fpow x m * fpow x n := by
  induction n with
  | zero => simp only [Nat.add_zero, fpow]; grind
  | succ k ih =>
    change fpow x (m + k) * x = fpow x m * (fpow x k * x)
    rw [ih]; grind

/-- Finite sum `∑_{i=0}^{n-1} f i` over a field `R`. -/
def fsum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => fsum f n + f n

/-- Headline 1: Finite sum additivity. -/
theorem fsum_add (f g : Nat → R) (n : Nat) :
    fsum (fun i => f i + g i) n = fsum f n + fsum g n := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih => simp only [fsum, ih]; grind

/-- Headline 2: Left scalar linearity of finite sums. -/
theorem fsum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    fsum (fun i => c * f i) n = c * fsum f n := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih => simp only [fsum, ih]; grind

theorem fsum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    fsum (fun i => f i * c) n = fsum f n * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih => simp only [fsum, ih]; grind

theorem fsum_sub (f g : Nat → R) (n : Nat) :
    fsum (fun i => f i - g i) n = fsum f n - fsum g n := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih => simp only [fsum, ih]; grind

theorem fsum_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    fsum f n = fsum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Headline 3: Exact double-sum interchange (finite Fubini theorem). -/
theorem fsum_swap (f : Nat → Nat → R) (m n : Nat) :
    fsum (fun i => fsum (fun j => f i j) n) m =
    fsum (fun j => fsum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [fsum]
    induction n with
    | zero => rfl
    | succ k ihk => simp only [fsum, ← ihk]; grind
  | succ k ih =>
    simp only [fsum, ih, ← fsum_add]

theorem fsum_const (c : R) (n : Nat) : fsum (fun _ => c) n = natR n * c := by
  induction n with
  | zero => simp only [fsum, natR]; grind
  | succ k ih => simp only [fsum, natR, ih]; grind

theorem fsum_telescope (g : Nat → R) (n : Nat) :
    fsum (fun i => g (i + 1) - g i) n = g n - g 0 := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih => simp only [fsum, ih]; grind

end RingSumUtils

section OrderedFieldUtils

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem mul_nonneg_of {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT R] in
theorem mul_pos_of {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Lean.Grind.OrderedRing.mul_pos ha hb

theorem natR_nonneg (n : Nat) : (0 : R) ≤ natR n := by
  induction n with
  | zero => simp only [natR]; grind
  | succ k ih => simp only [natR]; grind

theorem natR_pos {n : Nat} (hn : 0 < n) : (0 : R) < natR n := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    simp only [natR]
    cases k with
    | zero => simp only [natR]; grind
    | succ m =>
      have := ih (Nat.succ_pos m)
      grind

theorem sq_nonneg_of (a : R) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact mul_nonneg_of ha ha
  · have hna : 0 ≤ -a := by grind
    have h1 : 0 ≤ (-a) * (-a) := mul_nonneg_of hna hna
    have h2 : (-a) * (-a) = a * a := by grind
    grind

theorem mul_le_mul_left_of {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg_of hc (by grind)
  grind

theorem mul_le_mul_right_of {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := mul_nonneg_of (by grind) hc
  grind

theorem mul_lt_mul_left_of {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos_of hc (by grind)
  grind

theorem mul_lt_mul_right_of {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : 0 < (b - a) * c := mul_pos_of (by grind) hc
  grind

theorem inv_pos_of {a : R} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases h : 0 < a⁻¹
  · exact h
  · exfalso
    have hle : a⁻¹ ≤ 0 := by grind
    have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_left_of hle (by grind)
    grind

theorem div_nonneg_of {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 < b⁻¹ := inv_pos_of hb
  have h1 : 0 ≤ a * b⁻¹ := mul_nonneg_of ha (by grind)
  grind

theorem div_pos_of {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := inv_pos_of hb
  have h1 : 0 < a * b⁻¹ := mul_pos_of ha hinv
  grind

theorem div_le_iff_of {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_right_of h (by grind : (0 : R) ≤ b)
    grind
  · intro h
    have hinv := inv_pos_of hb
    have h1 := mul_le_mul_right_of h (by grind : (0 : R) ≤ b⁻¹)
    grind

theorem le_div_iff_of {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_right_of h (by grind : (0 : R) ≤ c)
    grind
  · intro h
    have hinv := inv_pos_of hc
    have h1 := mul_le_mul_right_of h (by grind : (0 : R) ≤ c⁻¹)
    grind

theorem div_lt_iff_of {a b c : R} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_right_of h hb
    grind
  · intro h
    have hinv := inv_pos_of hb
    have h1 := mul_lt_mul_right_of h hinv
    grind

theorem lt_div_iff_of {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_right_of h hc
    grind
  · intro h
    have hinv := inv_pos_of hc
    have h1 := mul_lt_mul_right_of h hinv
    grind

theorem div_le_div_right_of {a b c : R} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have hinv := inv_pos_of hc
  have h1 := mul_le_mul_right_of h (by grind : (0 : R) ≤ c⁻¹)
  grind

theorem div_le_div_left_of {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [div_le_iff_of hc]
  have h1 : a * b ≤ a * c := mul_le_mul_left_of hbc ha
  have h2 := (le_div_iff_of hb).mpr h1
  have h3 : (a / b) * c = (a * c) / b := by grind
  grind

theorem div_lt_div_left_of {a b c : R} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : 0 < c := by grind
  rw [div_lt_iff_of hc]
  have h1 : a * b < a * c := mul_lt_mul_left_of hbc ha
  have h2 := (lt_div_iff_of hb).mpr h1
  have h3 : (a / b) * c = (a * c) / b := by grind
  grind

theorem fpow_pos {x : R} (hx : 0 < x) (k : Nat) : 0 < fpow x k := by
  induction k with
  | zero => simp only [fpow]; grind
  | succ m ih => simp only [fpow]; exact mul_pos_of ih hx

/-- Headline 4: Monotonicity of finite sums. -/
theorem fsum_mono {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    fsum f n ≤ fsum g n := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih =>
    simp only [fsum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    grind

theorem fsum_nonneg {f : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ fsum f n := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ k ih =>
    simp only [fsum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    grind

theorem fsum_pos_of_exists {f : Nat → R} {n j : Nat}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hj : j < n) (hpos : 0 < f j) :
    0 < fsum f n := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    simp only [fsum]
    by_cases hjk : j = k
    · subst hjk
      have h1 := fsum_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
      grind
    · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
      have h1 := ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hlt
      have h2 := hnn k (Nat.lt_succ_self k)
      grind

theorem fsum_ge_term {f : Nat → R} {n j : Nat}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hj : j < n) :
    f j ≤ fsum f n := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    simp only [fsum]
    by_cases hjk : j = k
    · subst hjk
      have h1 := fsum_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
      grind
    · have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
      have h1 := ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hlt
      have h2 := hnn k (Nat.lt_succ_self k)
      grind

end OrderedFieldUtils

/--
Zero-axiom algebraic-analytic interface `LogExpModel R` over an ordered field `R`.
All 7 laws hold verbatim for `(Real.log, Real.exp)` on `ℝ`:
- `log_hh_lower`: Hermite–Hadamard midpoint bound `2(x-1)/(x+1) ≤ ln x` for `x ≥ 1`.
- `log_hh_upper`: Hermite–Hadamard trapezoid bound `ln x ≤ (x^2-1)/(2x)` for `x ≥ 1`.
-/
structure LogExpModel (R : Type) [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] where
  log : R → R
  exp : R → R
  log_mul : ∀ {x y : R}, 0 < x → 0 < y → log (x * y) = log x + log y
  log_hh_lower : ∀ {x : R}, 1 ≤ x → (2 * (x - 1)) / (x + 1) ≤ log x
  log_hh_upper : ∀ {x : R}, 1 ≤ x → log x ≤ (x * x - 1) / (2 * x)
  exp_pos : ∀ x : R, 0 < exp x
  exp_add : ∀ x y : R, exp (x + y) = exp x * exp y
  log_exp : ∀ x : R, log (exp x) = x
  exp_log : ∀ {x : R}, 0 < x → exp (log x) = x

section LogExpCoreTheorems

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
  (L : LogExpModel R)

/-- Headline 5: `log 1 = 0` from Hermite–Hadamard squeeze at `x = 1`. -/
theorem log_one : L.log 1 = 0 := by
  have hlo := L.log_hh_lower (x := (1 : R)) (by grind)
  have hhi := L.log_hh_upper (x := (1 : R)) (by grind)
  have h1 : (2 * ((1 : R) - 1)) / ((1 : R) + 1) = 0 := by grind
  have h2 : ((1 : R) * 1 - 1) / (2 * 1) = 0 := by grind
  grind

/-- Headline 6: `log (x⁻¹) = -log x` for `x > 0`. -/
theorem log_inv {x : R} (hx : 0 < x) : L.log x⁻¹ = -L.log x := by
  have h1 := L.log_mul hx (inv_pos_of hx)
  have h2 : x * x⁻¹ = 1 := by grind
  rw [h2, log_one L] at h1
  grind

/-- Headline 7: `log (x / y) = log x - log y` for `x, y > 0`. -/
theorem log_div {x y : R} (hx : 0 < x) (hy : 0 < y) :
    L.log (x / y) = L.log x - L.log y := by
  have h1 : x / y = x * y⁻¹ := by grind
  rw [h1, L.log_mul hx (inv_pos_of hy), log_inv L hy]
  grind

/-- Headline 8: `log (fpow x k) = natR k * log x` for `x > 0`. -/
theorem log_fpow {x : R} (hx : 0 < x) (k : Nat) :
    L.log (fpow x k) = natR k * L.log x := by
  induction k with
  | zero => simp only [fpow, natR, log_one L]; grind
  | succ m ih =>
    simp only [fpow, natR]
    rw [L.log_mul (fpow_pos hx m) hx, ih]
    grind

/-- Headline 9: Strict monotonicity of `log` on `(0, ∞)`. -/
theorem log_strictMono {x y : R} (hx : 0 < x) (hxy : x < y) : L.log x < L.log y := by
  have hy : 0 < y := by grind
  have hratio : 1 < y / x := (lt_div_iff_of hx).mpr (by grind)
  have hhh := L.log_hh_lower (by grind : (1 : R) ≤ y / x)
  rw [log_div L hy hx] at hhh
  have hnum : 0 < 2 * (y / x - 1) := by grind
  have hden : 0 < y / x + 1 := by grind
  have hpos : 0 < (2 * (y / x - 1)) / (y / x + 1) := div_pos_of hnum hden
  grind

theorem log_mono {x y : R} (hx : 0 < x) (hxy : x ≤ y) : L.log x ≤ L.log y := by
  by_cases heq : x = y
  · subst heq; grind
  · have hlt : x < y := by grind
    have := log_strictMono L hx hlt
    grind

/-- Headline 10: Global tangent inequality `log x ≤ x - 1` for ALL `x > 0`. -/
theorem log_le_sub_one {x : R} (hx : 0 < x) : L.log x ≤ x - 1 := by
  by_cases hge : 1 ≤ x
  · have hhh := L.log_hh_upper hge
    have h2x : 0 < 2 * x := by grind
    have hsq : 0 ≤ (x - 1) * (x - 1) := sq_nonneg_of (x - 1)
    have hbound : (x * x - 1) / (2 * x) ≤ x - 1 := (div_le_iff_of h2x).mpr (by grind)
    grind
  · have hlt : x < 1 := by grind
    have hu : 1 ≤ x⁻¹ := by
      have h1 : (1 : R) ≤ 1 / x := (le_div_iff_of hx).mpr (by grind)
      have h2 : (1 : R) / x = x⁻¹ := by grind
      grind
    have hhh := L.log_hh_lower hu
    rw [log_inv L hx] at hhh
    have h1x : 0 < 1 + x := by grind
    have hfrac : (2 * (x⁻¹ - 1)) / (x⁻¹ + 1) = (2 * (1 - x)) / (1 + x) := by
      have hxne : x ≠ 0 := by grind
      have h1xne : 1 + x ≠ 0 := by grind
      have hdenne : x⁻¹ + 1 ≠ 0 := by
        have := inv_pos_of hx
        grind
      grind
    rw [hfrac] at hhh
    have hstep : 1 - x ≤ (2 * (1 - x)) / (1 + x) := by
      rw [le_div_iff_of h1x]
      have h1 : 0 ≤ (1 - x) * (1 - x) := sq_nonneg_of (1 - x)
      grind
    grind

/-- Headline 11: Exponential identity `exp 0 = 1`. -/
theorem exp_zero : L.exp 0 = 1 := by
  have h1 := L.exp_log (x := (1 : R)) (by grind)
  rwa [log_one L] at h1

theorem exp_neg (x : R) : L.exp (-x) = (L.exp x)⁻¹ := by
  have h1 := L.exp_add x (-x)
  have h2 : x + -x = 0 := by grind
  rw [h2, exp_zero L] at h1
  have hpos := L.exp_pos x
  grind

theorem exp_sub (x y : R) : L.exp (x - y) = L.exp x / L.exp y := by
  have h1 : x - y = x + -y := by grind
  rw [h1, L.exp_add, exp_neg L y]
  grind

theorem exp_mono {x y : R} (hxy : x ≤ y) : L.exp x ≤ L.exp y := by
  by_cases h : L.exp x ≤ L.exp y
  · exact h
  · exfalso
    have hgt : L.exp y < L.exp x := by grind
    have hlog := log_strictMono L (L.exp_pos y) hgt
    rw [L.log_exp, L.log_exp] at hlog
    grind

theorem exp_strictMono {x y : R} (hxy : x < y) : L.exp x < L.exp y := by
  have hle := exp_mono L (by grind : x ≤ y)
  by_cases heq : L.exp x = L.exp y
  · exfalso
    have h1 := congrArg L.log heq
    rw [L.log_exp, L.log_exp] at h1
    grind
  · grind

/-- Headline 12: Elementary exponential lower bound `1 + x ≤ exp x` for all `x`. -/
theorem one_add_le_exp (x : R) : 1 + x ≤ L.exp x := by
  have h1 := log_le_sub_one L (L.exp_pos x)
  rw [L.log_exp] at h1
  grind

/-- Headline 13: Zero-calculus discrete Herbst exponential secant bound:
`(exp a - exp b)^2 ≤ ((a - b)^2 / 2) * (exp (2a) + exp (2b))` for ALL `a, b`. -/
theorem exp_sq_diff_le (a b : R) :
    (L.exp a - L.exp b) * (L.exp a - L.exp b) ≤
    ((a - b) * (a - b) / 2) * (L.exp (2 * a) + L.exp (2 * b)) := by
  have haux : ∀ u v : R, v ≤ u →
      (L.exp u - L.exp v) * (L.exp u - L.exp v) ≤
      ((u - v) * (u - v) / 2) * (L.exp (2 * u) + L.exp (2 * v)) := by
    intro u v hvu
    let x := L.exp (u - v)
    have hx_ge : 1 ≤ x := by
      have h1 : L.exp 0 ≤ L.exp (u - v) := exp_mono L (by grind)
      rwa [exp_zero L] at h1
    have huv : u - v = L.log x := (L.log_exp (u - v)).symm
    have hhh : (2 * (x - 1)) / (x + 1) ≤ u - v := by
      rw [huv]; exact L.log_hh_lower hx_ge
    have hx1_pos : 0 < x + 1 := by grind
    have hq_nonneg : 0 ≤ (2 * (x - 1)) / (x + 1) := div_nonneg_of (by grind) hx1_pos
    have hsq_uv : ((2 * (x - 1)) / (x + 1)) * ((2 * (x - 1)) / (x + 1)) ≤ (u - v) * (u - v) := by
      have h1 := mul_le_mul_right_of hhh hq_nonneg
      have h2 := mul_le_mul_left_of hhh (by grind : (0 : R) ≤ u - v)
      grind
    have halg : (x - 1) * (x - 1) ≤
        (((2 * (x - 1)) / (x + 1)) * ((2 * (x - 1)) / (x + 1)) / 2) * (x * x + 1) := by
      have hden : 0 < (x + 1) * (x + 1) := mul_pos_of hx1_pos hx1_pos
      have hdiff : 0 ≤ (x - 1) * (x - 1) * ((x - 1) * (x - 1)) :=
        mul_nonneg_of (sq_nonneg_of (x - 1)) (sq_nonneg_of (x - 1))
      have hnum : (x - 1) * (x - 1) * ((x + 1) * (x + 1)) ≤
          2 * (x - 1) * (x - 1) * (x * x + 1) := by grind
      have hdiv := (le_div_iff_of hden).mpr hnum
      have hrhs : (((2 * (x - 1)) / (x + 1)) * ((2 * (x - 1)) / (x + 1)) / 2) * (x * x + 1) =
          (2 * (x - 1) * (x - 1) * (x * x + 1)) / ((x + 1) * (x + 1)) := by
        have hx1ne : x + 1 ≠ 0 := by grind
        grind
      rw [hrhs]; exact hdiv
    have hstep1 : (x - 1) * (x - 1) ≤ ((u - v) * (u - v) / 2) * (x * x + 1) := by
      have hhalf : ((2 * (x - 1)) / (x + 1)) * ((2 * (x - 1)) / (x + 1)) / 2 ≤
          (u - v) * (u - v) / 2 := div_le_div_right_of hsq_uv (by grind)
      have hx2 : 0 ≤ x * x + 1 := by
        have := sq_nonneg_of x
        grind
      have hmul := mul_le_mul_right_of hhalf hx2
      grind
    have hev : 0 < L.exp v := L.exp_pos v
    have hpos_e2v : 0 ≤ L.exp v * L.exp v := by
      have := mul_pos_of hev hev
      grind
    have hmul2 := mul_le_mul_right_of hstep1 hpos_e2v
    have heu : L.exp u = x * L.exp v := by
      have hsum : (u - v) + v = u := by grind
      calc L.exp u = L.exp ((u - v) + v) := by rw [hsum]
        _ = x * L.exp v := L.exp_add (u - v) v
    have he2u : L.exp (2 * u) = (x * x) * (L.exp v * L.exp v) := by
      have h2u : 2 * u = u + u := by grind
      rw [h2u, L.exp_add, heu]
      grind
    have he2v_eq : L.exp (2 * v) = L.exp v * L.exp v := by
      have h2v : 2 * v = v + v := by grind
      rw [h2v, L.exp_add]
    rw [heu, he2u, he2v_eq]
    grind
  by_cases hab : b ≤ a
  · exact haux a b hab
  · have hba : a ≤ b := by grind
    have h1 := haux b a hba
    grind

/-- Headline 14: Quadratic relative-entropy lower bound (zero-calculus key for LSI ⇒ Poincaré):
for every `-1 < u ≤ M` with `M ≥ 0`, `(1 + u) log (1 + u) - u ≥ u^2 / (2 + M)`. -/
theorem phi_lower_bound {u M : R} (hu : -1 < u) (huM : u ≤ M) (hM : 0 ≤ M) :
    (u * u) / (2 + M) ≤ (1 + u) * L.log (1 + u) - u := by
  have h1u_pos : 0 < 1 + u := by grind
  by_cases hu0 : 0 ≤ u
  · have hhh := L.log_hh_lower (by grind : (1 : R) ≤ 1 + u)
    have h2u_pos : 0 < 2 + u := by grind
    have hmul := mul_le_mul_left_of hhh (by grind : 0 ≤ 1 + u)
    have halg : (1 + u) * ((2 * ((1 + u) - 1)) / ((1 + u) + 1)) - u = (u * u) / (2 + u) := by
      have hne : 2 + u ≠ 0 := by grind
      have hne2 : (1 + u) + 1 ≠ 0 := by grind
      grind
    have hcmp : (u * u) / (2 + M) ≤ (u * u) / (2 + u) :=
      div_le_div_left_of (sq_nonneg_of u) h2u_pos (by grind)
    grind
  · have hx_ge : 1 ≤ (1 + u)⁻¹ := by
      have h1 : (1 : R) ≤ 1 / (1 + u) := (le_div_iff_of h1u_pos).mpr (by grind)
      have h2 : (1 : R) / (1 + u) = (1 + u)⁻¹ := by grind
      grind
    have hhh := L.log_hh_upper hx_ge
    rw [log_inv L h1u_pos] at hhh
    have hmul := mul_le_mul_left_of
      (by grind : -(((1 + u)⁻¹ * (1 + u)⁻¹ - 1) / (2 * (1 + u)⁻¹)) ≤ L.log (1 + u))
      (by grind : 0 ≤ 1 + u)
    have halg : (1 + u) * (-(((1 + u)⁻¹ * (1 + u)⁻¹ - 1) / (2 * (1 + u)⁻¹))) - u = (u * u) / 2 := by
      have h1une : 1 + u ≠ 0 := by grind
      have hinvne : (1 + u)⁻¹ ≠ 0 := by
        have := inv_pos_of h1u_pos
        grind
      grind
    have hcmp : (u * u) / (2 + M) ≤ (u * u) / 2 :=
      div_le_div_left_of (sq_nonneg_of u) (by grind) (by grind)
    grind

/-- Headline 15: Exact rational lower bracket `82/119 ≤ log 2` from `2 = (4/3)^2 * (9/8)`. -/
theorem log_two_lower : (82 : R) / 119 ≤ L.log 2 := by
  have h43 : (0 : R) < (4 : R) / 3 := div_pos_of (by grind) (by grind)
  have h98 : (0 : R) < (9 : R) / 8 := div_pos_of (by grind) (by grind)
  have h2eq : (2 : R) = ((4 : R) / 3 * ((4 : R) / 3)) * ((9 : R) / 8) := by grind
  have hlog2 : L.log 2 = 2 * L.log ((4 : R) / 3) + L.log ((9 : R) / 8) := by
    rw [h2eq, L.log_mul (mul_pos_of h43 h43) h98, L.log_mul h43 h43]
    grind
  have hb1 := L.log_hh_lower (x := (4 : R) / 3) ((le_div_iff_of (by grind)).mpr (by grind))
  have hb2 := L.log_hh_lower (x := (9 : R) / 8) ((le_div_iff_of (by grind)).mpr (by grind))
  have hc1 : (2 * ((4 : R) / 3 - 1)) / ((4 : R) / 3 + 1) = (2 : R) / 7 := by grind
  have hc2 : (2 * ((9 : R) / 8 - 1)) / ((9 : R) / 8 + 1) = (2 : R) / 17 := by grind
  rw [hc1] at hb1
  rw [hc2] at hb2
  have hcomb : 2 * ((2 : R) / 7) + (2 : R) / 17 = (82 : R) / 119 := by grind
  grind

/-- Headline 16: Exact rational upper bracket `log 2 ≤ 101/144` from `2 = (4/3)^2 * (9/8)`. -/
theorem log_two_upper : L.log 2 ≤ (101 : R) / 144 := by
  have h43 : (0 : R) < (4 : R) / 3 := div_pos_of (by grind) (by grind)
  have h98 : (0 : R) < (9 : R) / 8 := div_pos_of (by grind) (by grind)
  have h2eq : (2 : R) = ((4 : R) / 3 * ((4 : R) / 3)) * ((9 : R) / 8) := by grind
  have hlog2 : L.log 2 = 2 * L.log ((4 : R) / 3) + L.log ((9 : R) / 8) := by
    rw [h2eq, L.log_mul (mul_pos_of h43 h43) h98, L.log_mul h43 h43]
    grind
  have hb1 := L.log_hh_upper (x := (4 : R) / 3) ((le_div_iff_of (by grind)).mpr (by grind))
  have hb2 := L.log_hh_upper (x := (9 : R) / 8) ((le_div_iff_of (by grind)).mpr (by grind))
  have hc1 : (((4 : R) / 3) * ((4 : R) / 3) - 1) / (2 * ((4 : R) / 3)) = (7 : R) / 24 := by grind
  have hc2 : (((9 : R) / 8) * ((9 : R) / 8) - 1) / (2 * ((9 : R) / 8)) = (17 : R) / 144 := by grind
  rw [hc1] at hb1
  rw [hc2] at hb2
  have hcomb : 2 * ((7 : R) / 24) + (17 : R) / 144 = (101 : R) / 144 := by grind
  grind

end LogExpCoreTheorems

end LsiHerbstObstructionsV2
