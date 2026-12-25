import Rates.ForcedFlow

/-! # Sufficient gain criterion using a lower bound on the inward speed -/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology NNReal

variable {f u γ y z : ℝ → ℝ} {U T x K c : ℝ}

private theorem half_flow_deriv (hz : Trajectory f x z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => z (s/2)) (f (z (t/2)) / 2) (Ici t) t := by
  have h := (hz.2 (t/2) (by rw [mem_Ici]; linarith)).comp t
    ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt (s := Ici t)
    (fun s hs => div_nonneg (ht.trans hs) zero_le_two)
  simpa [Function.comp_def, div_eq_mul_inv] using h

/-- If the final state is above the threshold, the curve lay strictly
above it throughout the preceding interval. Compare on that interval
with the unforced flow at half speed. -/
private theorem upper_of_threshold (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hg : KInf γ)
    (h : ∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x|)
    (hu : InputBound u U) (hy : ForcedTrajectory f u x y) (hz : Trajectory f |x| z)
    (hT : 0 ≤ T) : y T ≤ z (T/2) + γ U := by
  have hb := hg.nonneg hu.1
  have hspeed (r : ℝ) (hr : γ U ≤ r) : f r + 2*U ≤ 0 := by
    have hfr := hi.nonpos h0 (hb.trans hr)
    have H := h U hu.1 r (hr.trans (le_abs_self _))
    rw [abs_of_nonpos hfr] at H
    linarith
  have hbarrier : f (γ U) + U ≤ 0 := by linarith [hspeed (γ U) le_rfl, hu.1]
  by_cases hin : y T ≤ γ U
  · exact hin.trans (le_add_of_nonneg_left (hz.lower hf h0.ge le_rfl
      (by rw [hz.1]; exact abs_nonneg _) (div_nonneg hT zero_le_two)))
  have seg := hy.segment hu T
  have hprior (t : ℝ) (ht : t ∈ Icc 0 T) : γ U < y t :=
    lt_of_not_ge fun hstart => hin (seg.upper hu hf hbarrier ht hstart)
  have hzc : ContinuousOn (fun s => z (s/2)) (Icc 0 T) :=
    hz.2.continuousOn.comp (f := fun s => s/2) (by fun_prop)
      (fun _ ht => div_nonneg ht.1 zero_le_two)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn seg.2.1).union (isCompact_Icc.image_of_continuousOn hzc))
      hf.locallyLipschitzOn
  apply le_trans _ (le_add_of_nonneg_right hb)
  apply seg.compare hu (left_mem_Icc.mpr hT) hzc (v := fun s => f (z (s/2))/2)
    (k := L/2) (fun t ht => half_flow_deriv hz ht.1)
  · simpa [hz.1, hy.1] using le_abs_self x
  · intro t ht hzt
    have hm := Ico_subset_Icc_self ht
    have H := hL.dist_le_mul (y t) (Or.inl ⟨t, hm, rfl⟩) (z (t/2)) (Or.inr ⟨t, hm, rfl⟩)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzt)] at H
    linarith [(le_abs_self _).trans H, hspeed _ (hprior t hm).le]

private theorem estimate_of_threshold (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hg : KInf γ)
    (h : ∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x|)
    {φ ψ : ℝ → ℝ → ℝ} (hφ : ∀ x, Trajectory f x (φ x))
    (hψ : ∀ x, Trajectory (reflectField f) x (ψ x)) :
    ForcedEstimate f (fun r t => max (φ r (t/2)) (ψ r (t/2))) γ := by
  intro u U hu x
  refine ⟨exists_forced hf h0 hi hu x, fun y hy t ht => ?_⟩
  have hneg := upper_of_threshold (locallyLipschitz_reflectField hf) (by simp [reflectField, h0])
    hi.reflect hg (fun v hv r hr => by simpa [reflectField] using h v hv (-r) (by simpa using hr))
    hu.neg hy.neg (hψ _) ht
  simp only [Pi.neg_apply, abs_neg] at hneg
  have hpos := upper_of_threshold hf h0 hi hg h hu hy (hφ _) ht
  exact abs_le.mpr ⟨neg_le.mp (hneg.trans (add_le_add (le_max_right _ _) le_rfl)),
    hpos.trans (add_le_add (le_max_left _ _) le_rfl)⟩

theorem gain_of_threshold (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f) (hg : KInf γ)
    (h : ∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x|) : Gain f γ := by
  have hrf := locallyLipschitz_reflectField hf
  have hr0 : reflectField f 0 = 0 := by simp [reflectField, h0]
  choose φ hφ using ((gas_iff hf h0).mpr hi).2
  choose ψ hψ using ((gas_iff hrf hr0).mpr hi.reflect).2
  have hφ' := fun x => (hφ x).1
  have hψ' := fun x => (hψ x).1
  exact ⟨hg, _, (flow_kl hf h0 hi hφ').max (flow_kl hrf hr0 hi.reflect hψ'),
    estimate_of_threshold hf h0 hi hg h hφ' hψ'⟩

theorem gain_exp_of_threshold (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hg : KInf γ) (h : ∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x|)
    (_hK : 1 ≤ K) (_hc : 0 < c) (hE : Estimate f K c) :
    ForcedEstimate f (fun r t => K * exp (-(c/2) * t) * r) γ := by
  choose φ hφ using hE.1
  choose ψ hψ using hE.reflect.1
  intro u U hu x
  obtain ⟨hex, hest⟩ := estimate_of_threshold hf h0 hi hg h hφ hψ u U hu x
  refine ⟨hex, fun y hy t ht => (hest y hy t ht).trans (add_le_add ?_ le_rfl)⟩
  have hp := (le_abs_self _).trans (hE.2 _ _ (hφ |x|) (t/2) (div_nonneg ht zero_le_two))
  have hn := (le_abs_self _).trans (hE.reflect.2 _ _ (hψ |x|) (t/2) (div_nonneg ht zero_le_two))
  simpa only [abs_abs, show -c * (t/2) = -(c/2) * t by ring] using max_le hp hn

end Rates
