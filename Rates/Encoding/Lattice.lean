import Rates.Ring

/-! Rounding signed coordinates to the lattice of multiples of π. -/

noncomputable section
namespace Rates.Encoding
open Real
variable {ι : Type}

/-- Lattice point associated to a tuple of signed integers. -/
def lattice (k : ι → ℤ) : Option ι → ℝ
  | none => π
  | some i => π * k i

theorem sin_lattice (k : ι → ℤ) (i : Option ι) : sin (lattice k i) = 0 := by
  cases i with
  | none => exact sin_pi
  | some i => simp [lattice, mul_comm π, Real.sin_int_mul_pi]

private theorem sin_controls_distance {x : ℝ} {n : ℤ} (h : |x - π * (n : ℝ)| ≤ π / 2) :
    |x - π * (n : ℝ)| ≤ 2 * |sin x| := by
  have h₁ : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (mul_abs_le_abs_sin h)
  have hsin : |sin (x - π * (n : ℝ))| = |sin x| := by
    rw [mul_comm π _, sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  rw [hsin] at h₂
  linarith

private theorem round_integer (x : ℝ) :
    ∃ n : ℤ, |x - π * (n : ℝ)| ≤ 2 * |sin x| := by
  have hr := abs_sub_round (x / π)
  refine ⟨round (x / π), sin_controls_distance ?_⟩
  calc
    |x - π * (round (x / π) : ℝ)| = π * |x / π - (round (x / π) : ℝ)| := by
      conv_rhs => lhs; rw [← abs_of_pos pi_pos]
      rw [← abs_mul, mul_sub, mul_div_cancel₀ _ pi_ne_zero]
    _ ≤ π * (1 / 2) := by gcongr
    _ = π / 2 := by ring

private theorem round_first {x : ℝ} (hx : (x - 3)^2 ≤ 1) :
    |x - π| ≤ 2 * |sin x| := by
  have hx' : |x - 3| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hx) zero_le_one
  have h : |x - π * ((1 : ℤ) : ℝ)| ≤ π / 2 := by
    norm_num
    rw [abs_le] at *
    constructor <;> linarith [pi_gt_three, pi_lt_d2]
  simpa using sin_controls_distance h

variable [Fintype ι]

/-- A weighted sum of sine residuals at most one forces a nearby lattice point. -/
theorem near_lattice (X : Option ι → ℝ) {B : ℝ} (hB : 0 < B)
    (hx : (X none - 3)^2 ≤ 1)
    (hs : ∀ i, (B * sin (X i))^2 ≤ 1) :
    ∃ k : ι → ℤ, ‖X - lattice k‖ ≤ 2 / B := by
  choose k hk using fun i : ι => round_integer (X (some i))
  refine ⟨k, (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 / B)).mpr ?_⟩
  intro i
  have h₁ : |B * sin (X i)| ≤ 1 :=
    abs_le_of_sq_le_sq (by simpa using hs i) zero_le_one
  rw [abs_mul, abs_of_pos hB] at h₁
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine le_trans (b := 2 * |sin (X i)|) ?_ ?_
  · cases i with
    | none => exact round_first hx
    | some i => exact hk i
  · rw [le_div_iff₀ hB]
    linarith

/-- Two different integer tuples cannot label the same unit box. -/
theorem separate {k l : ι → ℤ} (h : ‖lattice k - lattice l‖ ≤ 2) : k = l := by
  funext i
  by_contra hi
  have ha : 1 ≤ |((k i : ℝ) - l i)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hh := (norm_le_pi_norm (lattice k - lattice l) (some i)).trans h
  rw [Real.norm_eq_abs, Pi.sub_apply, lattice, lattice, ← mul_sub, abs_mul,
    abs_of_pos pi_pos] at hh
  nlinarith [pi_gt_three]

end Rates.Encoding
