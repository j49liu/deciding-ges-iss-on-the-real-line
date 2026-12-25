import Rates.FastLogField
import Rates.ForcedLinear

/-! # A common input-to-state estimate for the logarithmic construction -/

noncomputable section
namespace Rates.DoubleLog
open Real Set Scalar Filter

def beta (r t : ℝ) := r * exp (-t/(2*(1+√r)))
def gamma (U : ℝ) := 4*U + 4*U^2

theorem beta_KL : KL beta := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ => beta p.1 p.2) := by
      unfold beta
      fun_prop (disch := intros; positivity)
    exact hc.continuousOn
  · intro t ht
    refine ⟨by simp [beta], ?_⟩
    intro x hx y hy hxy
    have h1 : -t/(2*(1+√x)) ≤ -t/(2*(1+√y)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left ht (by positivity) (by gcongr)
    exact mul_lt_mul_of_pos_of_nonneg' hxy (exp_le_exp.mpr h1) (exp_pos _) hy
  · intro r hr
    constructor
    · intro t _ s _ hts
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
        (div_lt_div_of_pos_right (neg_lt_neg hts) (by positivity))) hr
    · have ht : Tendsto (fun t : ℝ => -t/(2*(1+√r))) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const (by positivity)
      simpa [Function.comp_def] using! (tendsto_exp_atBot.comp ht).const_mul r

theorem gamma_KInf : KInf gamma := by
  refine ⟨by simp [gamma], by unfold gamma; fun_prop, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [mem_Ici] at hx hy
    unfold gamma
    nlinarith
  · apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M/4)] with x hx
    unfold gamma
    nlinarith

private theorem beta_deriv (r t : ℝ) :
    HasDerivAt (beta r) (-(beta r t)/(2*(1+√r))) t := by
  convert (((hasDerivAt_id' t).neg.div_const (2*(1+√r))).exp.const_mul r) using 1
  · rfl
  simp only [beta, Pi.neg_apply]
  ring

private theorem beta_range {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ beta r t ∧ beta r t ≤ r := by
  unfold beta
  exact ⟨by positivity, mul_le_of_le_one_right hr (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)))⟩

private theorem threshold {U : ℝ} (hu : 0 ≤ U) :
    2*U ≤ gamma U/(1+√(gamma U)) := by
  have hsq : √(gamma U) ≤ 1+2*U := sqrt_le_iff.mpr ⟨by positivity, by unfold gamma; nlinarith⟩
  rw [le_div_iff₀ (by positivity)]
  change 2*U*(1+√(gamma U)) ≤ 4*U+4*U^2
  linarith [mul_le_mul_of_nonneg_left hsq hu]

private theorem upper {f u y : ℝ → ℝ} {x U T : ℝ} (hm : Antitone f)
    (hb : ∀ x, 0 ≤ x → x/(1+√x) ≤ -f x)
    (hu : InputBound u U) (hy : ForcedTrajectory f u x y) (ht : 0 ≤ T) :
    y T ≤ beta (|x|) T + gamma U := by
  have hg := gamma_KInf.nonneg hu.1
  let z (t : ℝ) := beta (|x|) t + gamma U
  let v (t : ℝ) := -beta (|x|) t / (2*(1+√|x|))
  have hd (t : ℝ) : HasDerivAt z (v t) t := (beta_deriv _ _).add_const _
  apply (hy.segment hu T).compare hu (left_mem_Icc.mpr ht) (z := z) (v := v) (k := 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
  · simpa [z, beta, hy.1] using (le_abs_self x).trans (le_add_of_nonneg_right hg)
  intro t htime hz
  obtain ⟨h0,h1⟩ := beta_range (abs_nonneg x) htime.1
  have hg' : gamma U ≤ y t := (le_add_of_nonneg_left h0).trans hz
  have hy' : beta (|x|) t ≤ y t := (le_add_of_nonneg_right hg).trans hz
  have hh : beta (|x|) t/(1+√|x|) ≤ -f (beta (|x|) t) :=
    (div_le_div_of_nonneg_left h0 (by positivity) (add_le_add_right (sqrt_le_sqrt h1) _)).trans
      (hb _ h0)
  have hp : 2*U ≤ -f (gamma U) := (threshold hu.1).trans (hb _ hg)
  have hv : v t = -(beta (|x|) t/(1+√|x|))/2 := by unfold v; field_simp
  linarith [hm hg', hm hy']

theorem forced {Q : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (h : Restricted Q) (hc : Tuned Q c) (e : ℕ) :
    ForcedEstimate (field Q c e) beta gamma := by
  have hm := antitone_of_deriv_nonpos (fun x => (field_deriv h hc e x).differentiableAt)
    (fun x => (derivative_bounds h hc e x).2.le)
  have hf := (field_syntax h hc).analytic e
  intro u U hu x
  refine ⟨exists_forced hf.contDiff.locallyLipschitz (zero _ _ _) (inward _ _ _) hu x, ?_⟩
  intro y hy t ht
  have hn := hy.neg
  have he : reflectField (field Q c e) = field Q c e := by
    funext s
    simp [reflectField, odd Q c e s]
  rw [he] at hn
  have hneg := upper hm (force hc e) hu.neg hn ht
  rw [Pi.neg_apply, abs_neg] at hneg
  exact abs_le.mpr ⟨neg_le.mp hneg, upper hm (force hc e) hu hy ht⟩

end Rates.DoubleLog
