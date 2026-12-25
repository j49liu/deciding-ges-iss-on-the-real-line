import Rates.Encoding.Polynomial

/-! Quantitative estimates for the column index throughout each unit box. -/

noncomputable section
namespace Rates.Encoding
open Real Scalar
variable {m : ℕ}

theorem label_good : Good (fun _ (X : Ambient m) => label X) :=
  Good.add ⟨.one, fun _ => .one⟩ (squares_good none)

theorem label_one (X : Ambient m) : 1 ≤ label X := by
  unfold label squares
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem block_le_norm_sq (k : Index m → ℤ) (i : Slot m) :
    (block k i : ℝ) ≤ ‖lattice k‖^2 := by
  have hs : squares (lattice k) i ≤ ∑ _a : Fin 4, ‖lattice k‖^2 := by
    apply Finset.sum_le_sum
    intro a _
    have h := norm_le_pi_norm (lattice k) (some (i,a))
    rw [Real.norm_eq_abs] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [squares_lattice] at hs
  simp at hs
  nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ π^2 by nlinarith [pi_gt_three])
    (Nat.cast_nonneg (α := ℝ) (block k i))]

private theorem compare_squares {X Y : Ambient m} (h : ‖X-Y‖ ≤ 1) (i : Slot m) :
    squares X i ≤ 2 * squares Y i + 8 := by
  have hh : squares X i ≤ ∑ a : Fin 4, (2 * Y (some (i,a))^2 + 2) := by
    apply Finset.sum_le_sum
    intro a _
    have hd := (norm_le_pi_norm (X-Y) (some (i,a))).trans h
    rw [Real.norm_eq_abs, Pi.sub_apply] at hd
    nlinarith [sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2,
      sq_nonneg (X (some (i,a)) - 2 * Y (some (i,a)))]
  norm_num [squares, Finset.sum_add_distrib, ← Finset.mul_sum] at hh ⊢
  exact hh

theorem label_upper {X : Ambient m} {k : Index m → ℤ} (h : ‖X-lattice k‖ ≤ 1) :
    label X ≤ 40 * (1 + block k none) := by
  have h₁ := compare_squares h none
  rw [squares_lattice] at h₁
  unfold label
  nlinarith [mul_le_mul_of_nonneg_right (show π^2 ≤ 16 by nlinarith [pi_gt_three, pi_le_four])
    (Nat.cast_nonneg (α := ℝ) (block k none))]

theorem label_lower {X : Ambient m} {k : Index m → ℤ} (h : ‖X-lattice k‖ ≤ 1) :
    (block k none : ℝ) ≤ 4 * label X := by
  rw [norm_sub_rev] at h
  have h₁ := compare_squares h none
  rw [squares_lattice] at h₁
  have h₂ := label_one X
  unfold label at *
  nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ π^2 by nlinarith [pi_gt_three])
    (Nat.cast_nonneg (α := ℝ) (block k none))]

end Rates.Encoding
