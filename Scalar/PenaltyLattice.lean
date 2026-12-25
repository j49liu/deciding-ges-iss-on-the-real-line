import Scalar.PenaltyData

/-!
# Detecting natural numbers by sine

Use a distinguished coordinate close to π. Squaring every remaining
coordinate forces nonnegative integers when we round to multiples of π.
The formula itself never uses π or a square root.
-/

noncomputable section
namespace Scalar.Penalty

open Real

variable {ι : Type}

/-- The high level variables for the polynomial have a nonnegative tail. -/
def lift (X : Option ι → ℝ) : Option ι → ℝ
  | none => X none
  | some i => X (some i) ^ 2

/-- The lattice point corresponding to a natural witness. -/
def lattice (k : ι → ℕ) : Option ι → ℝ
  | none => π
  | some i => π * k i

/-- A point of the initial space above the specified lattice point. -/
def witness (k : ι → ℕ) : Option ι → ℝ
  | none => π
  | some i => √(π * k i)

theorem lift_witness (k : ι → ℕ) : lift (witness k) = lattice k := by
  ext i
  cases i with
  | none => rfl
  | some i => exact Real.sq_sqrt (by positivity : 0 ≤ π * k i)

theorem sin_lattice (k : ι → ℕ) (i : Option ι) : sin (lattice k i) = 0 := by
  cases i with
  | none => exact sin_pi
  | some i => simp [lattice, mul_comm π, Real.sin_nat_mul_pi]

private theorem sin_controls_distance {x : ℝ} {n : ℕ} (h : |x - π * (n : ℝ)| ≤ π / 2) :
    |x - π * (n : ℝ)| ≤ 2 * |sin x| := by
  have h₁ : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (mul_abs_le_abs_sin h)
  have hsin : |sin (x - π * (n : ℝ))| = |sin x| := by
    rw [mul_comm π _, sin_sub_nat_mul_pi, abs_mul, abs_pow]
    simp
  rw [hsin] at h₂
  linarith

private theorem round_nonnegative {x : ℝ} (hx : 0 ≤ x) :
    ∃ n : ℕ, |x - π * (n : ℝ)| ≤ 2 * |sin x| := by
  have hr := abs_sub_round (x / π)
  have hr₀ : 0 ≤ round (x / π) := by
    by_contra! h
    have h₁ : (round (x / π) : ℝ) ≤ -1 := by
      exact_mod_cast (show round (x / π) ≤ -1 by omega)
    linarith [(abs_le.mp hr).2, div_nonneg hx pi_pos.le]
  refine ⟨(round (x / π)).toNat, sin_controls_distance ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hr₀]
  calc
    |x - π * (round (x / π) : ℝ)| = π * |x / π - (round (x / π) : ℝ)| := by
      conv_rhs => lhs; rw [← abs_of_pos pi_pos]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ pi_ne_zero]
    _ ≤ π * (1 / 2) := by gcongr
    _ = π / 2 := by ring

private theorem round_first {x : ℝ} (hx : (x - 3)^2 ≤ 1) :
    |x - π| ≤ 2 * |sin x| := by
  have hx' : |x - 3| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hx) zero_le_one
  have h : |x - π * ((1 : ℕ) : ℝ)| ≤ π / 2 := by
    norm_num
    rw [abs_le] at *
    constructor <;> linarith [pi_gt_three, pi_lt_d2]
  simpa using sin_controls_distance h

variable [Fintype ι]

theorem witness_norm (k : ι → ℕ) (i : ι) :
    π * max 1 (k i : ℝ) ≤ ‖witness k‖ ^ 2 := by
  have h (j : Option ι) : (witness k j) ^ 2 ≤ ‖witness k‖ ^ 2 := by
    have hg := norm_le_pi_norm (witness k) j
    rw [Real.norm_eq_abs] at hg
    exact sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2
  rw [mul_max_of_nonneg _ _ pi_pos.le, mul_one]
  apply max_le
  · exact le_trans (show π ≤ π^2 by nlinarith [pi_gt_three]) (h none)
  · simpa only [witness, sq_sqrt (by positivity : 0 ≤ π * k i)] using h (some i)

theorem norm_le_lift (X : Option ι → ℝ) : ‖X‖ ≤ ‖lift X‖ + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖lift X‖ + 1)).mpr
  intro i
  have h := norm_le_pi_norm (lift X) i
  cases i with
  | none => exact h.trans (by linarith)
  | some i =>
    rw [Real.norm_eq_abs, lift, abs_of_nonneg (sq_nonneg _)] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (X (some i) + 1), sq_nonneg (X (some i) - 1)]

/-- A weighted sum of sine residuals at most one forces a nearby lattice point. -/
theorem near_lattice (X : Option ι → ℝ) {B : ℝ} (hB : 0 < B)
    (hx : (X none - 3)^2 ≤ 1)
    (hs : ∀ i, (B * sin (lift X i))^2 ≤ 1) :
    ∃ k : ι → ℕ, ‖lift X - lattice k‖ ≤ 2 / B := by
  choose k hk using fun i : ι => round_nonnegative (sq_nonneg (X (some i)))
  refine ⟨k, (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 / B)).mpr ?_⟩
  intro i
  have h₁ : |B * sin (lift X i)| ≤ 1 :=
    abs_le_of_sq_le_sq (by simpa using hs i) zero_le_one
  rw [abs_mul, abs_of_pos hB] at h₁
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine le_trans (b := 2 * |sin (lift X i)|) ?_ ?_
  · cases i with
    | none => exact round_first hx
    | some i => exact hk i
  · rw [le_div_iff₀ hB]
    linarith

end Scalar.Penalty
