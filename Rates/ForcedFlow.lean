import Rates.ForcedNecessary

/-!
# The comparison function from the unforced flow

Uniqueness backwards on a compact interval gives strict order in the
initial value. Grönwall's inequality gives joint continuity. Each of
the two positive flows, run at half speed, is therefore of class KL.
-/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology

variable {f y z : ℝ → ℝ} {x r t : ℝ}

theorem trajectory_strict (hf : LocallyLipschitz f)
    (hy : Trajectory f x y) (hz : Trajectory f r z) (hx : x < r) (ht : 0 ≤ t) : y t < z t := by
  by_contra! hn
  have hcy : ContinuousOn y (Icc 0 t) := hy.2.continuousOn.mono Icc_subset_Ici_self
  have hcz : ContinuousOn z (Icc 0 t) := hz.2.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht (hcy.sub hcz)
    (show (0 : ℝ) ∈ _ from ⟨by simpa [hy.1, hz.1] using hx.le, sub_nonneg.mpr hn⟩)
  have hys := hcy.mono (Icc_subset_Icc_right hs.2)
  have hzs := hcz.mono (Icc_subset_Icc_right hs.2)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hys).union (isCompact_Icc.image_of_continuousOn hzs))
      hf.locallyLipschitzOn
  have hu := ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (fun _ _ => hK)
    hys (fun w hw => ((hy.2 w hw.1.le).hasDerivAt (Ici_mem_nhds hw.1)).hasDerivWithinAt)
    (fun w hw => Or.inl ⟨w, Ioc_subset_Icc_self hw, rfl⟩)
    hzs (fun w hw => ((hz.2 w hw.1.le).hasDerivAt (Ici_mem_nhds hw.1)).hasDerivWithinAt)
    (fun w hw => Or.inr ⟨w, Ioc_subset_Icc_self hw, rfl⟩) (sub_eq_zero.mp heq)
  exact hx.ne (hy.1.symm.trans ((hu (left_mem_Icc.mpr hs.1)).trans hz.1))

private theorem trajectory_dist (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    {M : ℝ} {K : NNReal} (hK : LipschitzOnWith K f (Icc 0 M))
    (hy : Trajectory f x y) (hz : Trajectory f r z) (hx : x ∈ Icc 0 M) (hr : r ∈ Icc 0 M)
    (ht : 0 ≤ t) : dist (y t) (z t) ≤ dist x r * exp (K * t) := by
  have hb := hi.nonpos h0 (hx.1.trans hx.2)
  simpa using dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => Icc 0 M)
    (a := 0) (b := t) (δ := dist x r) (fun _ _ => hK)
    (hy.2.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hy.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => hy.confined hf h0.ge hb hx hs.1)
    (hz.2.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hz.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => hz.confined hf h0.ge hb hr hs.1)
    (by rw [hy.1, hz.1]) t (right_mem_Icc.mpr ht)

private theorem flow_continuous (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x, Trajectory f x (φ x)) :
    ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  let N := 𝓝[Ici 0 ×ˢ Ici 0] (x,t)
  have htend : Tendsto (fun p : ℝ × ℝ => φ x p.2) N (𝓝 (φ x t)) :=
    ((hφ x).2.continuousOn t ht).comp continuous_snd.continuousWithinAt (fun _ h => h.2)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := 0) (b := x+1)) hf.locallyLipschitzOn
  have h0' : Tendsto (fun p : ℝ × ℝ => dist p.1 x * exp (K * p.2)) N (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ => dist p.1 x * exp (K * p.2)) := by fun_prop
    simpa only [dist_self, zero_mul] using
      (hc.continuousWithinAt (s := Ici 0 ×ˢ Ici 0) (x := (x,t))).tendsto
  have hs : ∀ᶠ p in N, p.1 ≤ x+1 :=
    ((continuous_fst.continuousWithinAt (s := Ici 0 ×ˢ Ici 0)
      (x := (x,t))).tendsto.eventually (gt_mem_nhds (lt_add_one x))).mono fun _ h => le_of_lt h
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := h0'.add (tendsto_iff_dist_tendsto_zero.mp htend)
  rw [zero_add] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
  filter_upwards [hs, self_mem_nhdsWithin] with p hp hmem
  have hdist := trajectory_dist hf h0 hi hK (hφ p.1) (hφ x)
    ⟨hmem.1, hp⟩ ⟨hx, (lt_add_one x).le⟩ hmem.2
  exact (dist_triangle _ _ _).trans (add_le_add hdist le_rfl)

private theorem half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x/2 := by linarith


theorem flow_kl (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x, Trajectory f x (φ x)) : KL (fun r t => φ r (t/2)) := by
  refine ⟨?_, fun t ht => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · exact (flow_continuous hf h0 hi hφ).comp
      (f := fun p : ℝ × ℝ => (p.1, p.2/2)) (by fun_prop)
        (fun _ hp => ⟨hp.1, half_nonneg hp.2⟩)
  · exact (hφ 0).unique (constant_trajectory h0) hf (half_nonneg ht)
  · exact fun _ _ _ _ hxy => trajectory_strict hf (t := t/2) (hφ _) (hφ _) hxy (half_nonneg ht)
  · have hdec : StrictAntiOn (φ r) (Ici 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _) (hφ r).2.continuousOn ?_
      intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [((hφ r).2 t ht.le |>.hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact hi.neg (trajectory_strict hf (constant_trajectory h0) (hφ r) hr ht.le)
    exact fun _ hs _ ht hst => hdec (half_nonneg hs) (half_nonneg ht) (div_lt_div_of_pos_right hst zero_lt_two)
  · exact ((hφ r).tendsto_of_mem_basin hf (((gas_iff hf h0).mpr hi).2 r)).comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))

theorem KL.max {β δ : ℝ → ℝ → ℝ} (hb : KL β) (hd : KL δ) :
    KL (fun r t => max (β r t) (δ r t)) := by
  refine ⟨hb.1.sup hd.1, fun t ht => ?_, fun r hr => ?_⟩
  · obtain ⟨hb0, hbm⟩ := hb.2.1 t ht
    obtain ⟨hd0, hdm⟩ := hd.2.1 t ht
    exact ⟨by simp only [hb0, hd0, max_self],
      fun _ hx _ hy hxy => max_lt_max (hbm hx hy hxy) (hdm hx hy hxy)⟩
  · obtain ⟨hbm, hbl⟩ := hb.2.2 r hr
    obtain ⟨hdm, hdl⟩ := hd.2.2 r hr
    exact ⟨fun _ hx _ hy hxy => max_lt_max (hbm hx hy hxy) (hdm hx hy hxy),
      by simpa only [max_self] using hbl.max hdl⟩

end Rates
