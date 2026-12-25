import Rates.FastCoefficients
import Rates.Basic

/-! # Analytic drifts with derivative in [−1,0) -/

noncomputable section
namespace Rates.DoubleLog
open Real Set

variable {Q : ℕ → ℝ → ℝ} {c : ℕ → ℝ}

def damping (Q : ℕ → ℝ → ℝ) (e : ℕ) (y : ℝ) :=
  weight Q e y / (weight Q e y + y^2)

def field (Q : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (e : ℕ) (x : ℝ) :=
  -x * damping Q e (clock (c e) x)

theorem field_syntax (h : Restricted Q) (hc : Tuned Q c) : Logarithmic (field Q c) := by
  have ht := clock_syntax hc.expr (fun e => (hc.pos e).le)
  have hw := (weight_restricted h).compose_logarithmic ht
  exact .mul Logarithmic.time.neg (hw.div (hw.add (ht.pow 2)) (by
    intro e x
    exact ne_of_gt (add_pos_of_pos_of_nonneg (one_pos.trans_le (weight_one _ _ _)) (sq_nonneg _))))

theorem odd (Q : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (e : ℕ) : Function.Odd (field Q c e) := by
  intro x
  simp [field]

@[simp] theorem zero (Q : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (e : ℕ) : field Q c e 0 = 0 := by
  simp [field]

theorem inward (Q : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (e : ℕ) : Inward (field Q c e) := by
  intro x hx
  rw [field, ← mul_assoc, mul_neg, neg_mul, neg_lt_zero]
  unfold damping weight
  exact mul_pos (mul_self_pos.mpr hx) (by positivity)

def rate (y H G X : ℝ) :=
  (-H*(H+y^2) + 2*X*y*H - (X*G)*y^2)/(H+y^2)^2

theorem field_deriv (h : Restricted Q) (hc : Tuned Q c) (e : ℕ) (x : ℝ) :
    let y := clock (c e) x
    HasDerivAt (field Q c e)
      (rate y (weight Q e y) (deriv (weight Q e) y) (x*speed (c e) x)) x := by
  let y := clock (c e) x
  have hd := ((weight_restricted h).sineRing.analytic_line e y (mem_univ _)).differentiableAt
  have ht := clock_deriv (hc.pos e).le x
  have he := hd.hasDerivAt.comp x ht
  have hw : 0 < weight Q e y := one_pos.trans_le (weight_one _ _ _)
  have hden : weight Q e y + y^2 ≠ 0 := by positivity
  have hh := (hasDerivAt_id' x).neg.mul (he.div (he.add (ht.pow 2)) hden)
  convert hh using 1
  · rfl
  simp only [rate, Pi.neg_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply, y, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  unfold y at hden
  field_simp
  ring

theorem slope (h : Restricted Q) (hc : Tuned Q c) (e : ℕ) :
    HasDerivAt (field Q c e) (-1) 0 := by
  have hw : 0 < weight Q e 0 := one_pos.trans_le (weight_one _ _ _)
  convert field_deriv h hc e 0 using 1
  simp [rate]
  field_simp

private theorem rate_bound {y H G X : ℝ} (hy : 0 ≤ y) (hH : 1 ≤ H) (hx : 0 ≤ X)
    (hu : 2*X*y ≤ 1/2) (hv : |X*G| ≤ 1/2) : -1 ≤ rate y H G X ∧ rate y H G X < 0 := by
  have h₀ : 0 < H := by linarith
  have hm : 1 ≤ H + y^2 := by nlinarith
  obtain ⟨h1,h2⟩ := abs_le.mp hv
  unfold rate
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg y),
      show 0 ≤ 2*X*y*H by positivity, mul_le_mul_of_nonneg_right hm (sq_nonneg y), sq_nonneg y]
  · linarith [mul_le_mul_of_nonneg_right hu h₀.le, mul_le_mul_of_nonneg_right h1 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hH (show 0 ≤ H+y^2 by positivity)]

theorem derivative_bounds (h : Restricted Q) (hc : Tuned Q c) (e : ℕ) (x : ℝ) :
    -1 ≤ deriv (field Q c e) x ∧ deriv (field Q c e) x < 0 := by
  rw [(field_deriv h hc e x).deriv]
  obtain ⟨h0,h1,h2⟩ := hc.variation e x
  exact rate_bound (nonneg (hc.pos e).le x) (weight_one _ _ _) h0 h1 h2

theorem lipschitz (h : Restricted Q) (hc : Tuned Q c) (e : ℕ) :
    LipschitzWith 1 (field Q c e) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (field_deriv h hc e x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_le]
  obtain ⟨h1,h2⟩ := derivative_bounds h hc e x
  exact ⟨h1, by linarith⟩

theorem force (hc : Tuned Q c) (e : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x/(1+√x) ≤ - field Q c e x := by
  let y := clock (c e) x
  have hw := weight_one Q e y
  have hw' := one_pos.trans_le hw
  have hy : y^2 ≤ √x := clock_bound (hc.pos e).le (by linarith [hc.le e]) hx
  rw [field, neg_mul, neg_neg, damping, show x/(1+√x) = x * (1/(1+√x)) by ring]
  apply mul_le_mul_of_nonneg_left _ hx
  change 1/(1+√x) ≤ weight Q e y / (weight Q e y+y^2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hw (sqrt_nonneg x)]

end Rates.DoubleLog
