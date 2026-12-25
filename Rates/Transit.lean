import Rates.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Transit times on either side of an equilibrium -/
noncomputable section
namespace Rates
open Scalar Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

variable {f : ℝ → ℝ} {K c x t a b : ℝ} {γ : ℝ → ℝ}

theorem Estimate.inward (h : Estimate f K c) (hf : LocallyLipschitz f)
    (h0 : f 0 = 0) (hc : 0 < c) : Inward f := by
  intro y hy
  apply sign_of_mem_basin hf h0 _ hy
  obtain ⟨z,hz⟩ := h.1 y
  refine ⟨z,hz,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simp only [Real.norm_eq_abs]
  have hlim : Tendsto (fun s : ℝ => -c*s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have hlim' := ((tendsto_exp_atBot.comp hlim).const_mul K).mul_const |y|
  simp only [Function.comp_def,mul_zero,zero_mul] at hlim'
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono fun s hs => h.2 _ _ hz s hs) hlim'

def Time (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, (-f x)⁻¹

def TimeBound (f : ℝ → ℝ) (K c : ℝ) :=
  ∀ a b : ℝ, 0 < a → a ≤ b → c * Time f a b ≤ log (b/a) + log K

theorem Inward.neg (h : Inward f) (hx : 0 < x) : f x < 0 :=
  neg_of_mul_neg_right (h x hx.ne') hx.le

theorem Inward.reflect (h : Inward f) : Inward (reflectField f) := by
  intro x hx
  simpa [reflectField] using h (-x) (neg_ne_zero.mpr hx)

theorem inv_cont (hf : Continuous f) (hs : Inward f) :
    ContinuousOn (fun y => (-f y)⁻¹) (Ioi 0) :=
  hf.neg.continuousOn.inv₀ fun _ hy => neg_ne_zero.mpr (hs.neg hy).ne

theorem inv_int (hf : Continuous f) (hs : Inward f) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun y => (-f y)⁻¹) volume a b :=
  ((inv_cont hf hs).mono (fun _ h => lt_of_lt_of_le (lt_min ha hb) h.1)).intervalIntegrable

theorem trajectory_time (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hs : Inward f) (hx : 0 < x) (hg : Trajectory f x γ) (ht : 0 ≤ t)
    (ha : 0 < γ t) : Time f (γ t) x = t := by
  have hp (s : ℝ) (hs' : s ∈ Icc 0 t) : 0 < γ s := by
    by_contra! hbad
    exact ha.not_ge (hg.upper hf h0.le hs'.1 hbad hs'.2)
  have hd (s : ℝ) (hs' : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun u => Time f (γ u) x) 1 (Ici 0) s := by
    have hpos := hp s hs'
    have hmeas : StronglyMeasurableAtFilter (fun y => (-f y)⁻¹) (𝓝 (γ s)) volume :=
      hf.continuous.neg.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    have hder := integral_hasDerivAt_left (inv_int hf.continuous hs hpos hx) hmeas
      ((inv_cont hf.continuous hs).continuousAt (Ioi_mem_nhds hpos))
    have he := hder.comp_hasDerivWithinAt s (hg.2 s hs'.1)
    have hn := (hs.neg hpos).ne
    simpa [Time, Function.comp_def, inv_neg,hn] using he
  have ho := integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Time f (γ s) x)
    (f' := fun _ => (1:ℝ)) ht
    (fun s hs => (hd s hs).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Ici_mem_nhds hs.1))
    intervalIntegrable_const
  simpa [Time,hg.1] using ho.symm

theorem time_bound_iff (hK : 0 < K) (hx : 0 < x) (ha : 0 < a) :
    c * t ≤ log (x/a) + log K ↔ a ≤ K * exp (-c * t) * x := by
  rw [← Real.log_mul (by positivity) hK.ne', Real.le_log_iff_exp_le (by positivity : 0 < x/a*K),
    neg_mul, exp_neg]
  field_simp


theorem Estimate.time (h : Estimate f K c) (hf : LocallyLipschitz f)
    (h0 : f 0 = 0) (hK : 0 < K) (hc : 0 < c) : TimeBound f K c := by
  intro a b ha hab
  have hb := ha.trans_le hab
  have hs := h.inward hf h0 hc
  obtain ⟨γ,hγ,ht⟩ := ((gas_iff hf h0).mpr hs).2 b
  obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually_lt_const ha)).exists
  obtain ⟨s,hs',hsa⟩ := intermediate_value_Icc' hT
    (hγ.2.continuousOn.mono Icc_subset_Ici_self) (show a ∈ Icc (γ T) (γ 0) from
      ⟨hT'.le, hγ.1.symm ▸ hab⟩)
  subst a
  rw [trajectory_time hf h0 hs hb hγ hs'.1 ha, time_bound_iff hK hb ha]
  simpa only [abs_of_pos ha,abs_of_pos hb] using h.2 _ _ hγ s hs'.1

theorem Estimate.reflect (h : Estimate f K c) : Estimate (reflectField f) K c := by
  constructor
  · intro y
    obtain ⟨g,hg⟩ := h.1 (-y)
    exact ⟨-g, by simpa using hg.reflect⟩
  · intro y g hg t ht
    have hr : Trajectory f (-y) (-g) := by simpa [reflectField] using hg.reflect
    simpa using h.2 _ _ hr t ht

theorem bound_pos (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hK : 0 < K) (h : TimeBound f K c) (hx : 0 ≤ x) (hg : Trajectory f x γ)
    (ht : 0 ≤ t) : |γ t| ≤ K * exp (-c * t) * |x| := by
  have hfx : f x ≤ 0 := by
    rcases hx.eq_or_lt with hx|hx
    · rw [←hx,h0]
    · exact (hi.neg hx).le
  obtain ⟨hlo,hhi⟩ := hg.confined hf h0.ge hfx (right_mem_Icc.mpr hx) ht
  rw [abs_of_nonneg hlo, abs_of_nonneg hx]
  rcases hlo.eq_or_lt with he|ha
  · rw [←he]; positivity
  have hb := ha.trans_le hhi
  rw [←time_bound_iff hK hb ha]
  simpa only [trajectory_time hf h0 hi hb hg ht ha] using h _ _ ha hhi

theorem estimate_of_time (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hK : 0 < K) (hp : TimeBound f K c) (hn : TimeBound (reflectField f) K c) :
    Estimate f K c := by
  refine ⟨fun x => ?_,fun x g hg t ht => ?_⟩
  · obtain ⟨g,hg,-⟩ := ((gas_iff hf h0).mpr hi).2 x
    exact ⟨g,hg⟩
  rcases le_total 0 x with hx|hx
  · exact bound_pos hf h0 hi hK hp hx hg ht
  simpa using bound_pos (locallyLipschitz_reflectField hf) (by simp [reflectField,h0])
    hi.reflect hK hn (neg_nonneg.mpr hx) hg.reflect ht

theorem odd_estimate (hf : LocallyLipschitz f) (ho : Function.Odd f) (hi : Inward f)
    (hK : 0 < K) (hp : TimeBound f K c) : Estimate f K c := by
  have h0 := ho 0
  simp only [neg_zero] at h0
  have hr : reflectField f = f := by funext x; simp [reflectField,ho x]
  exact estimate_of_time hf (by linarith) hi hK hp (hr.symm ▸ hp : TimeBound (reflectField f) K c)
end Rates
