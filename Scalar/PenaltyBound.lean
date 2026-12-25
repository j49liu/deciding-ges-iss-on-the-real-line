import Scalar.PenaltyLattice

/-!
# A polynomial weight for residuals

The same polynomial Lipschitz estimate will be used twice. It controls
the distance to an exact lattice solution here, then the approximation
of a witness by the curve. The weighting factor belongs to the input
language because its leading constant is chosen to be a natural number.
-/

noncomputable section
namespace Scalar

open Real

variable {ι : Type} [Fintype ι]

/-- A Lipschitz estimate with polynomial growth uniform in the parameter. -/
def PolyLip (f : ℕ → (ι → ℝ) → ℝ) (C : ℝ) (d : ℕ) : Prop :=
  ∀ (e : ℕ) (X Y : ι → ℝ), |f e X - f e Y| ≤
    C * (1 + e + ‖X‖ + ‖Y‖)^d * ‖X - Y‖

namespace Penalty

def size (e : ℕ) (X : ι → ℝ) : ℝ := 5 + e + 2 * ∑ i, X i ^ 2

def weight (K d e : ℕ) (X : ι → ℝ) : ℝ := K * size e X ^ d

theorem size_lower (e : ℕ) (X : ι → ℝ) : 1 ≤ size e X := by
  unfold size
  have : 0 ≤ ∑ i, X i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [(Nat.cast_nonneg (α := ℝ) e)]

theorem weight_lower {K : ℕ} (hK : 1 ≤ (K : ℝ)) (d e : ℕ) (X : ι → ℝ) :
    1 ≤ weight K d e X := by
  exact hK.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (size_lower e X)))

private theorem size_controls_norm (e : ℕ) (X Y : ι → ℝ) (h : ‖X - Y‖ ≤ 2) :
    1 + e + ‖X‖ + ‖Y‖ ≤ size e X := by
  have hs : 0 ≤ ∑ i, X i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx : ‖X‖ ≤ 1 + ∑ i, X i ^ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + ∑ i, X i ^ 2)).mpr
    intro i
    have hi : X i ^ 2 ≤ ∑ j, X j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (X j)) (Finset.mem_univ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (X i + 1), sq_nonneg (X i - 1)]
  unfold size
  linarith [norm_le_norm_add_norm_sub X Y]

/-- Rounding a point in the weighted sublevel set yields a lattice point
with output of absolute value strictly less than one. -/
theorem small_at_lattice {f : ℕ → (ι → ℝ) → ℝ} {C : ℝ} {d K : ℕ}
    (hc : 0 < C) (hl : PolyLip f C d) (hK : 2 * C + 1 < (K : ℝ))
    {e : ℕ} {X Y : ι → ℝ}
    (hs : (weight K d e X * f e X)^2 ≤ 1)
    (hxy : ‖X - Y‖ ≤ 2 / weight K d e X) :
    |f e Y| < 1 := by
  let B := weight K d e X
  let L := size e X ^ d
  have hb : 1 ≤ B := weight_lower (by linarith) _ _ _
  have hb' : 0 < B := by linarith
  have hL : 1 ≤ L := one_le_pow₀ (size_lower e X)
  have hdist : ‖X - Y‖ ≤ 2 := hxy.trans (div_le_self (by norm_num) hb)
  have hx : |B * f e X| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hs) zero_le_one
  rw [abs_mul, abs_of_pos hb'] at hx
  have hd : B * |f e X - f e Y| ≤ 2 * C * L := by
    calc
      _ ≤ B * (C * (1 + e + ‖X‖ + ‖Y‖)^d * ‖X - Y‖) :=
        mul_le_mul_of_nonneg_left (hl e X Y) hb'.le
      _ ≤ B * (C * size e X ^ d * (2 / B)) := by
        gcongr
        exact size_controls_norm e X Y hdist
      _ = 2 * C * L := by unfold L; field_simp
  have hbound : 2 * C * L + 1 < B := by
    calc
      _ ≤ (2 * C + 1) * L := by linarith
      _ < K * L := mul_lt_mul_of_pos_right hK (by linarith)
      _ = B := rfl
  have hy := abs_sub_abs_le_abs_sub (f e Y) (f e X)
  rw [abs_sub_comm (f e Y)] at hy
  have hh := mul_le_mul_of_nonneg_left hy hb'.le
  apply lt_of_mul_lt_mul_left _ hb'.le
  linarith

/-- Multiplication by a power of π preserves the gap between zero and
a nonzero integer. -/
theorem int_gap {a : ℤ} (d : ℕ) (h : |π ^ d * (a : ℝ)| < 1) : a = 0 := by
  by_contra ha
  have h₁ : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  rw [abs_mul, abs_of_pos (pow_pos pi_pos d)] at h
  exact (not_lt_of_ge (h₁.trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ (show 1 ≤ π by linarith [pi_gt_three]))))) h

end Penalty
end Scalar
