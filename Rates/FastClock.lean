import Rates.FastSyntax

/-! # Slowing an argument by two logarithms -/

noncomputable section
namespace Rates.DoubleLog
open Real Set

/-- The coefficient may depend on the parameter, but remains rational. -/
def clock (c x : ℝ) := log (1+c*log (1+x^2))

variable {c x : ℝ}

@[simp] theorem clock_zero (c : ℝ) : clock c 0 = 0 := by simp [clock]

@[simp] theorem clock_neg (c x : ℝ) : clock c (-x) = clock c x := by simp [clock]

theorem inner (hc : 0 ≤ c) (x : ℝ) : 1 ≤ 1+c*log (1+x^2) :=
  le_add_of_nonneg_right (mul_nonneg hc (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))))

theorem nonneg (hc : 0 ≤ c) (x : ℝ) : 0 ≤ clock c x := log_nonneg (inner hc x)

theorem log_sqrt_bound (hx : 0 ≤ x) : log (1+x) ≤ √x := by
  have hd (z : ℝ) :
      HasDerivAt (fun t => t - log (1+t^2)) (1 - 2*z/(1+z^2)) z := by
    convert (hasDerivAt_id' z).fun_sub (((hasDerivAt_pow 2 z).const_add 1).log (by positivity))
      using 1
    norm_num
  have hm : Monotone (fun t => t - log (1+t^2)) := by
    apply monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    intro z
    rw [(hd z).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z-1)]
  have h := hm (sqrt_nonneg x)
  simpa [sq_sqrt hx,sub_nonneg] using h

theorem clock_bound (hc : 0 ≤ c) (hc' : c ≤ 1/4) (hx : 0 ≤ x) : clock c x^2 ≤ √x := by
  have hl := log_nonneg (le_add_of_nonneg_right (sq_nonneg x) : 1 ≤ 1+x^2)
  have hh : log (1+x^2) ≤ 2 * log (1+x) := by
    have h1 : 1+x^2 ≤ (1+x)^2 := by nlinarith
    have hh := log_le_log (by positivity) h1
    rwa [log_pow, Nat.cast_ofNat] at hh
  have h := log_sqrt_bound (mul_nonneg hc hl)
  calc
    _ ≤ (√(c*log (1+x^2)))^2 := (sq_le_sq₀ (nonneg hc x) (by positivity)).mpr h
    _ = c*log (1+x^2) := sq_sqrt (mul_nonneg hc hl)
    _ ≤ 1/4 * (2 * √x) := by
      apply mul_le_mul hc' _ hl (by norm_num)
      linarith [log_sqrt_bound hx]
    _ ≤ _ := by linarith [sqrt_nonneg x]

theorem onto (hc : 0 < c) {y : ℝ} (hy : 0 < y) : ∃ x : ℝ, 0 < x ∧ clock c x = y := by
  let t := (exp y-1)/c
  have ht : 0 < t := div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hy)) hc
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  refine ⟨√(exp t-1), sqrt_pos.mpr hx, ?_⟩
  rw [clock, sq_sqrt hx.le, add_sub_cancel, log_exp, show c * t = exp y-1 by
    unfold t; field_simp, add_sub_cancel, log_exp]

def speed (c x : ℝ) := (c * (2*x/(1+x^2)))/(1+c*log (1+x^2))

theorem clock_deriv (hc : 0 ≤ c) (x : ℝ) : HasDerivAt (clock c) (speed c x) x := by
  have h1 := one_pos.trans_le (inner hc x)
  have hi := ((hasDerivAt_pow 2 x).const_add 1).log (by positivity)
  convert ((hi.const_mul c).const_add 1).log h1.ne' using 1
  · rfl
  norm_num [speed]

theorem speed_range (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ x * speed c x ∧ x * speed c x ≤ (2*c)/exp (clock c x) := by
  have hi := one_pos.trans_le (inner hc x)
  unfold clock speed
  rw [exp_log hi]
  constructor
  · field_simp
    nlinarith [mul_nonneg hc (sq_nonneg x)]
  · field_simp
    linarith

theorem clock_syntax {t : ℕ → ℝ} (hs : Logarithmic (fun e _ => t e)) (hc : ∀ e, 0 ≤ t e) :
    Logarithmic (fun e => clock (t e)) := by
  have h₁ := Logarithmic.one.add (Logarithmic.time.pow 2)
  exact (Logarithmic.one.add (hs.mul (h₁.log (by intros; positivity)))).log
    (fun e x => one_pos.trans_le (inner (hc e) x))

end Rates.DoubleLog
