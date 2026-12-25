import Scalar.PenaltyBound
import Scalar.Ring

/-! # Uniform growth and difference bounds for sine polynomials -/

namespace Scalar.SineRing

open Real
variable {ι : Type} [Fintype ι] {f : ℕ → (ι → ℝ) → ℝ}

private theorem base_lower (e : ℕ) (X Y : ι → ℝ) : 1 ≤ 1 + (e : ℝ) + ‖X‖ + ‖Y‖ := by
  linarith [Nat.cast_nonneg (α := ℝ) e, norm_nonneg X, norm_nonneg Y]

private theorem growth_with_difference (hf : SineRing f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ (e : ℕ) (X Y : ι → ℝ),
      |f e X| ≤ C * (1 + (e : ℝ) + ‖X‖ + ‖Y‖)^d ∧
      |f e X - f e Y| ≤ C * (1 + (e : ℝ) + ‖X‖ + ‖Y‖)^d * ‖X - Y‖ := by
  induction hf with
  | const k =>
    refine ⟨1 + |(k : ℝ)|, by linarith [abs_nonneg (k : ℝ)], 0, ?_⟩
    intro e X Y
    simp only [pow_zero, mul_one, sub_self, abs_zero]
    exact ⟨by linarith, by positivity⟩
  | param =>
    refine ⟨1, le_rfl, 1, ?_⟩
    intro e X Y
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e), one_mul, pow_one, sub_self, abs_zero]
    exact ⟨by linarith [norm_nonneg X, norm_nonneg Y], by positivity⟩
  | coord i =>
    refine ⟨1, le_rfl, 1, ?_⟩
    intro e X Y
    simp only [one_mul, pow_one]
    constructor
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm X i).trans (by linarith [Nat.cast_nonneg (α := ℝ) e, norm_nonneg Y])
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (X - Y) i).trans
        (le_mul_of_one_le_left (norm_nonneg _) (base_lower e X Y))
  | @add f g _ _ hf hg =>
    obtain ⟨C,hC,d,hf⟩ := hf
    obtain ⟨D,hD,k,hg⟩ := hg
    refine ⟨C + D, by linarith, d + k, ?_⟩
    intro e X Y
    let R := 1 + (e : ℝ) + ‖X‖ + ‖Y‖
    have hR := base_lower e X Y
    have h : C * R^d + D * R^k ≤ (C + D) * R^(d+k) := by
      rw [add_mul]
      have hc : 0 ≤ C := by linarith
      have hd : 0 ≤ D := by linarith
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (Nat.le_add_right _ _)) hc)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_left _ _)) hd)
    obtain ⟨af,bf⟩ := hf e X Y
    obtain ⟨ag,bg⟩ := hg e X Y
    constructor
    · exact ((abs_add_le _ _).trans (add_le_add af ag)).trans h
    · rw [add_sub_add_comm]
      refine ((abs_add_le _ _).trans (add_le_add bf bg)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  | @mul f g _ _ hf hg =>
    obtain ⟨C,hC,d,hf⟩ := hf
    obtain ⟨D,hD,k,hg⟩ := hg
    have hcd : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD
    refine ⟨2 * C * D, by linarith, d + k, ?_⟩
    intro e X Y
    let R := 1 + (e : ℝ) + ‖X‖ + ‖Y‖
    have hc : 0 < C := by linarith
    have hd : 0 < D := by linarith
    have hr : 0 < R := lt_of_lt_of_le zero_lt_one (base_lower e X Y)
    obtain ⟨af,bf⟩ := hf e X Y
    obtain ⟨ag,bg⟩ := hg e X Y
    have ag' : |g e Y| ≤ D * R^k := by
      simpa only [R, add_right_comm _ ‖Y‖ ‖X‖] using (hg e Y X).1
    constructor
    · rw [abs_mul]
      calc
        _ ≤ (C * R^d) * (D * R^k) := mul_le_mul af ag (abs_nonneg _) (by positivity)
        _ = (C * D) * R^(d+k) := by rw [pow_add]; ring
        _ ≤ (2 * C * D) * R^(d+k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [show f e X * g e X - f e Y * g e Y =
            f e X * (g e X - g e Y) + (f e X - f e Y) * g e Y by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (C * R^d) * (D * R^k * ‖X-Y‖) + (C * R^d * ‖X-Y‖) * (D * R^k) :=
          add_le_add (mul_le_mul af bg (abs_nonneg _) (by positivity))
                     (mul_le_mul bf ag' (abs_nonneg _) (by positivity))
        _ = 2 * C * D * R^(d+k) * ‖X-Y‖ := by rw [pow_add]; ring
  | @sin f _ ih =>
    obtain ⟨C,hC,d,hf⟩ := ih
    refine ⟨C,hC,d,?_⟩
    intro e X Y
    exact ⟨(abs_sin_le_one _).trans
       (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (base_lower e X Y))),
      (abs_sin_sub_sin_le _ _).trans (hf e X Y).2⟩

/-- Every sine polynomial admits a joint polynomially growing Lipschitz bound
in its real arguments and its natural parameter. -/
theorem polynomial_lipschitz (hf : SineRing f) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, PolyLip f C d := by
  obtain ⟨C,hC,d,h⟩ := growth_with_difference hf
  exact ⟨C, lt_of_lt_of_le zero_lt_one hC, d, fun e X Y => (h e X Y).2⟩

end Scalar.SineRing
