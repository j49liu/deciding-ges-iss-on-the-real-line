import Rates.ForcedLinear
import Rates.Transit

/-! # One-sided derivative bounds and a quantitative linear gain -/

noncomputable section
namespace Rates
open Real Set Scalar intervalIntegral
variable {f : ℝ → ℝ} {L K c a b r σ : ℝ}

namespace OneSided

private theorem affine (hf : LocallyLipschitz f) (hi : Inward f)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (hσ : σ^2 = 1)
    {P : ℝ → ℝ} (hd : ∀ x, HasDerivAt P (σ*L) x)
    (hb : ∀ x ∈ Icc a b, -f x ≤ P x) :
    σ * (log (P b) - log (P a)) ≤ L * Time f a b := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < P x :=
    (neg_pos.mpr (hi.neg (ha.trans_le hx.1))).trans_le (hb x hx)
  have hderiv (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun y => (σ/L) * log (P y)) (P x)⁻¹ x := by
    convert ((hd x).log (hp x hx).ne').const_mul (σ/L) using 1
    have hpx := hp x hx
    field_simp
    nlinarith
  have h1 : (σ/L) * log (P b) - (σ/L) * log (P a) ≤ Time f a b := by
    apply sub_le_integral_of_hasDeriv_right_of_le (g := fun y => (σ/L) * log (P y))
      (g' := fun x => (P x)⁻¹) hab
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · exact ((inv_cont hf.continuous hi).mono (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)).integrableOn_Icc
    exact fun x hx => one_div_le_one_div_of_le (neg_pos.mpr (hi.neg (ha.trans hx.1)))
      (hb x (Ioo_subset_Icc_self hx)) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le
  field_simp at h1
  linarith

private theorem log_bound (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0)
    (h : Estimate f K c) (hK : 1 ≤ K) (hc : 0 < c) (hL : 0 < L)
    (hd : (∀ x, deriv f x ≤ L) ∨ (∀ x, -L ≤ deriv f x)) (hr : 0 < r) :
    ∃ q : ℝ, -f r + L*r/2 ≤ q ∧ log q - log (-f r) ≤ L * (log (2*K) / c) := by
  have hi := h.inward hf.locallyLipschitz h0 hc
  have hK₀ : 0 < K := by linarith
  have ht (x : ℝ) (hx : 0 < x) : Time f x (2*x) ≤ log (2*K) / c := by
    rw [le_div_iff₀ hc, mul_comm, log_mul (by norm_num) hK₀.ne']
    have hh := h.time hf.locallyLipschitz h0 hK₀ hc x (2*x) hx (by linarith)
    rwa [mul_div_cancel_right₀ _ hx.ne'] at hh
  have hfd := hf.differentiable (by norm_num)
  rcases hd with hd|hd
  · let P := fun x => -f r + L * (r-x)
    have dp (x) : HasDerivAt P ((-1)*L) x := by
      convert (((hasDerivAt_id' x).const_sub r).const_mul L).const_add (-f r) using 1
      ring
    have hp (x : ℝ) (hx : x ∈ Icc (r/2) r) : -f x ≤ P x := by
      dsimp [P]
      rcases hx.2.eq_or_lt with rfl|hxr
      · simp
      obtain ⟨z, -, hz⟩ := exists_deriv_eq_slope f hxr hf.continuous.continuousOn
        hfd.differentiableOn
      have hs := hd z
      rw [hz, div_le_iff₀ (by linarith : 0 < r-x)] at hs
      linarith
    have he := affine hf.locallyLipschitz hi (by positivity) (by linarith) hL (by norm_num) dp hp
    have ht' := ht (r/2) (by positivity)
    rw [show 2*(r/2) = r by ring] at ht'
    refine ⟨P (r/2), by dsimp [P]; linarith, ?_⟩
    rw [show P r = -f r by simp [P]] at he
    linarith [mul_le_mul_of_nonneg_left ht' hL.le]
  · let P := fun x => -f r + L * (x-r)
    have dp (x) : HasDerivAt P (1*L) x := by
      convert (((hasDerivAt_id' x).sub_const r).const_mul L).const_add (-f r) using 1
      ring
    have hp (x : ℝ) (hx : x ∈ Icc r (2*r)) : -f x ≤ P x := by
      dsimp [P]
      rcases hx.1.eq_or_lt with rfl|hrx
      · simp
      obtain ⟨z, -, hz⟩ := exists_deriv_eq_slope f hrx hf.continuous.continuousOn
        hfd.differentiableOn
      have hs := hd z
      rw [hz, le_div_iff₀ (by linarith : 0 < x-r)] at hs
      linarith
    have he := affine hf.locallyLipschitz hi hr (by linarith) hL (by norm_num) dp hp
    refine ⟨P (2*r), by dsimp [P]; nlinarith, ?_⟩
    rw [show P r = -f r by simp [P]] at he
    linarith [mul_le_mul_of_nonneg_left (ht r hr) hL.le]

def constant (K c L : ℝ) := 2 * (exp (L * (log (2*K) / c)) - 1) / L

theorem positive (hK : 1 ≤ K) (hc : 0 < c) (hL : 0 < L) : 0 < constant K c L := by
  have hl : 0 < log (2*K) := log_pos (by linarith)
  have : 0 < exp (L * (log (2*K) / c)) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold constant
  positivity

private theorem ray (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0)
    (h : Estimate f K c) (hK : 1 ≤ K) (hc : 0 < c) (hL : 0 < L)
    (hd : (∀ x, deriv f x ≤ L) ∨ (∀ x, -L ≤ deriv f x)) (hr : 0 < r) :
    r^2 ≤ -constant K c L * r * f r := by
  obtain ⟨q,hq,hlog⟩ := log_bound hf h0 h hK hc hL hd hr
  have hp := neg_pos.mpr ((h.inward hf.locallyLipschitz h0 hc).neg hr)
  have hq₀ : 0 < q := by nlinarith
  rw [← log_div hq₀.ne' hp.ne', log_le_iff_le_exp (by positivity), div_le_iff₀ hp] at hlog
  have h1 : r ≤ constant K c L * -f r := by
    unfold constant
    rw [← mul_div_assoc] at hlog
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left h1 hr.le]

theorem sector (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0)
    (h : Estimate f K c) (hK : 1 ≤ K) (hc : 0 < c) (hL : 0 < L)
    (hd : (∀ x, deriv f x ≤ L) ∨ (∀ x, -L ≤ deriv f x)) :
    Sector f (constant K c L) := by
  intro r
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · exact ray hf h0 h hK hc hL hd hr
  · simp
  have hf' : ContDiff ℝ 1 (reflectField f) := (hf.comp contDiff_id.neg).neg
  have hder (x) : deriv (reflectField f) x = deriv f (-x) := by
    have hh := ((hf.differentiable (by norm_num) (-x)).hasDerivAt.comp x
      (hasDerivAt_id' x).neg).neg
    change deriv (fun y => -f (-y)) x = _
    convert hh.deriv using 1
    · rfl
    simp
  have hd' : (∀ x, deriv (reflectField f) x ≤ L) ∨ (∀ x, -L ≤ deriv (reflectField f) x) := by
    simp only [hder]
    exact hd.imp (fun hh x => hh (-x)) (fun hh x => hh (-x))
  have hneg := ray hf' (by simp [reflectField,h0]) h.reflect hK hc hL hd' (neg_pos.mpr hr)
  simp [reflectField] at hneg
  linarith

end OneSided

/-- Proposition 7.1. A uniform one-sided bound on the derivative suffices. -/
theorem Estimate.one_sided_gain (h : Estimate f K c) (hf : ContDiff ℝ 1 f)
    (h0 : f 0 = 0) (hK : 1 ≤ K) (hc : 0 < c) (hL : 0 < L)
    (hd : (∀ x, deriv f x ≤ L) ∨ (∀ x, -L ≤ deriv f x)) :
    Gain f (fun U => 2 * (exp (L * (log (2*K) / c)) - 1) / L * U) :=
  (OneSided.sector hf h0 h hK hc hL hd).gain hf.locallyLipschitz h0 (OneSided.positive hK hc hL)

end Rates
