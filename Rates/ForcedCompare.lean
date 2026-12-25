import Rates.ForcedInput

/-!
# Scalar comparison for bounded inputs

The barrier argument uses the right slopes of the input primitive. Thus
the exceptional null set for the input bound plays no role at a contact
with the barrier.
-/

noncomputable section
namespace Rates
open MeasureTheory Set Filter Scalar
open scoped Topology NNReal

variable {u f y z v : ℝ → ℝ} {x s T U k : ℝ}

def Segment (f u : ℝ → ℝ) (x : ℝ) (y : ℝ → ℝ) (T : ℝ) : Prop :=
  y 0 = x ∧ ContinuousOn y (Icc 0 T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r => y r - drive u r) (f (y t)) (Ici 0) t

theorem ForcedTrajectory.segment (hy : ForcedTrajectory f u x y) (hu : InputBound u U) (T : ℝ) :
    Segment f u x y T :=
  ⟨hy.1, (hy.continuous hu).mono Icc_subset_Ici_self, fun t ht => hy.2 t ht.1⟩

theorem Segment.mono (hy : Segment f u x y T) (hs : s ≤ T) : Segment f u x y s :=
  ⟨hy.1, hy.2.1.mono (Icc_subset_Icc_right hs),
    fun t ht => hy.2.2 t ⟨ht.1, ht.2.trans_le hs⟩⟩

theorem Segment.neg (hy : Segment f u x y T) : Segment (reflectField f) (-u) (-x) (-y) T := by
  refine ⟨by simp [hy.1], hy.2.1.neg, fun t ht => ?_⟩
  simpa [reflectField, drive, intervalIntegral.integral_neg, sub_eq_add_neg, add_comm, Pi.neg_def] using (hy.2.2 t ht).neg

theorem Segment.unique (hy : Segment f u x y T) (hz : Segment f u x z T)
    (hf : LocallyLipschitz f) : EqOn y z (Icc 0 T) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hy.2.1).union (isCompact_Icc.image_of_continuousOn hz.2.1))
      hf.locallyLipschitzOn
  have der : ∀ t ∈ Ico 0 T, HasDerivWithinAt (y-z) (f (y t) - f (z t)) (Ici t) t := by
    intro t ht
    simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using
      ((hy.2.2 t ht).sub (hz.2.2 t ht)).mono (Ici_subset_Ici.mpr ht.1)
  have bd (t : ℝ) (ht : t ∈ Ico 0 T) : ‖f (y t) - f (z t)‖ ≤ K * ‖(y-z) t‖ := by
    simpa only [dist_eq_norm, Pi.sub_apply] using
      hK.dist_le_mul (y t) (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
        (z t) (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  exact fun t ht => sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hy.2.1.sub hz.2.1) der (by simp [hy.1, hz.1]) bd t ht)

theorem ForcedTrajectory.unique (hy : ForcedTrajectory f u x y) (hz : ForcedTrajectory f u x z)
    (hf : LocallyLipschitz f) (hu : InputBound u U) : EqOn y z (Ici 0) :=
  fun t ht => (hy.segment hu t).unique (hz.segment hu t) hf (right_mem_Icc.mpr ht)

private theorem last_contact {d : ℝ → ℝ} (hc : ContinuousOn d (Icc s T)) (hs : s ≤ T)
    (h0 : d s ≤ 0) (hT : 0 < d T) :
    ∃ a ∈ Icc s T, d a = 0 ∧ ∀ t ∈ Icc a T, 0 ≤ d t := by
  let S := Icc s T ∩ d ⁻¹' {0}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs hc (show (0 : ℝ) ∈ _ from ⟨h0, hT.le⟩)
  obtain ⟨a, ⟨ha, ha0⟩, hmax⟩ := hS.exists_isGreatest ⟨t, ht, he⟩
  change d a = 0 at ha0
  refine ⟨a, ha, ha0, fun t ht => ?_⟩
  by_contra! hn
  have hst := ha.1.trans ht.1
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc ht.2 (hc.mono (Icc_subset_Icc_left hst))
    (show (0 : ℝ) ∈ _ from ⟨hn.le, hT.le⟩)
  have hwa : w ≤ a := hmax ⟨⟨hst.trans hw.1, hw.2⟩, hw0⟩
  exact hn.ne ((le_antisymm (hw.1.trans hwa) ht.1) ▸ ha0)

/-- It suffices to test the comparison inequality above the barrier.
The constant k may have either sign. -/
theorem Segment.compare (hy : Segment f u x y T) (hu : InputBound u U) (hs : s ∈ Icc 0 T)
    (hc : ContinuousOn z (Icc s T))
    (hd : ∀ t ∈ Ico s T, HasDerivWithinAt z (v t) (Ici t) t)
    (h0 : y s ≤ z s)
    (h : ∀ t ∈ Ico s T, z t ≤ y t → f (y t) - v t + U ≤ k * (y t - z t)) :
    y T ≤ z T := by
  by_contra! hn
  have hcont : ContinuousOn (y-z) (Icc s T) := (hy.2.1.mono (Icc_subset_Icc_left hs.1)).sub hc
  obtain ⟨a, ha, ha0, hpos⟩ := last_contact hcont hs.2 (sub_nonpos.mpr h0) (sub_pos.mpr hn)
  have slope_bd : ∀ t ∈ Ico a T, ∀ r : ℝ, f (y t) - v t + U < r →
      ∃ᶠ w in 𝓝[>] t, (w-t)⁻¹ * ((y-z) w - (y-z) t) < r := by
    intro t ht r hr
    have hst := ha.1.trans ht.1
    have ht0 := hs.1.trans hst
    have der := (((hy.2.2 t ⟨ht0, ht.2⟩).mono (Ici_subset_Ici.mpr ht0)).sub
      (hd t ⟨hst, ht.2⟩)).mono Ioi_subset_Ici_self
    have limit := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp der
    apply Eventually.frequently
    filter_upwards [limit.eventually (gt_mem_nhds (show f (y t) - v t < r-U by linarith)),
      self_mem_nhdsWithin] with w hw htw
    have hw' := sub_pos.mpr (show t < w from htw)
    have hdu := (le_abs_self _).trans (hu.drive_dist ht0 (ht0.trans (le_of_lt htw)))
    rw [abs_of_pos hw'] at hdu
    rw [slope_def_field, div_lt_iff₀ hw'] at hw
    rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hw']
    simp only [Pi.sub_apply] at hw ⊢
    linarith
  have fin := le_gronwallBound_of_liminf_deriv_right_le
    (hcont.mono (Icc_subset_Icc_left ha.1)) slope_bd ha0.le (K := k) (ε := 0)
    (fun t ht => by
      rw [add_zero]
      exact h t ⟨ha.1.trans ht.1, ht.2⟩ (sub_nonneg.mp (hpos t (Ico_subset_Icc_self ht))))
    T (right_mem_Icc.mpr ha.2)
  rw [gronwallBound_ε0_δ0] at fin
  exact hn.not_ge (sub_nonpos.mp fin)


theorem Inward.nonpos (hi : Inward f) (h0 : f 0 = 0) {r : ℝ} (hr : 0 ≤ r) : f r ≤ 0 := by
  rcases hr.eq_or_lt with rfl|hp
  · exact h0.le
  · exact le_of_not_gt (fun hp' => (hi r hp.ne').not_ge (mul_nonneg hp.le hp'.le))

theorem Inward.nonneg (hi : Inward f) (h0 : f 0 = 0) {r : ℝ} (hr : r ≤ 0) : 0 ≤ f r := by
  rcases hr.eq_or_lt with rfl|hn
  · exact h0.ge
  · exact le_of_not_gt (fun hn' => (hi r hn.ne).not_ge (mul_nonneg_of_nonpos_of_nonpos hn.le hn'.le))

/-- Comparison with a stationary upper barrier. -/
theorem Segment.upper (hy : Segment f u x y T) (hu : InputBound u U) (hf : LocallyLipschitz f)
    {b : ℝ} (hb : f b + U ≤ 0) (hs : s ∈ Icc 0 T) (h : y s ≤ b) : y T ≤ b := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hy.2.1).union (isCompact_singleton (x := b)))
      hf.locallyLipschitzOn
  apply hy.compare hu hs (z := fun _ => b) (v := fun _ => 0) (k := K) continuousOn_const
    (fun t _ => (hasDerivAt_const t b).hasDerivWithinAt) h
  intro t ht hbt
  have H := hK.dist_le_mul (y t) (Or.inl ⟨t, ⟨hs.1.trans ht.1, ht.2.le⟩, rfl⟩) b (Or.inr rfl)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbt)] at H
  linarith [(le_abs_self _).trans H]

private theorem Segment.growth_upper (hy : Segment f u x y T) (hu : InputBound u U) (hT : 0 ≤ T)
    (hf : ∀ r : ℝ, 0 ≤ r → f r ≤ 0) : y T ≤ |x| + T*U := by
  refine hy.compare hu (left_mem_Icc.mpr hT) (z := fun t => |x| + t*U) (v := fun _ => U)
    (k := 0) (by fun_prop) (fun t _ => ?_) (by simpa [hy.1] using le_abs_self x) ?_
  · simpa using (((hasDerivAt_id' t).mul_const U).const_add |x|).hasDerivWithinAt (s := Ici t)
  · intro t ht h
    simpa using hf (y t) ((add_nonneg (abs_nonneg _) (mul_nonneg ht.1 hu.1)).trans h)

theorem Segment.growth (hy : Segment f u x y T) (hu : InputBound u U) (hT : 0 ≤ T)
    (hp : ∀ r : ℝ, 0 ≤ r → f r ≤ 0) (hn : ∀ r : ℝ, r ≤ 0 → 0 ≤ f r) :
    |y T| ≤ |x| + T*U := by
  have h := hy.neg.growth_upper hu.neg hT (fun r hr => neg_nonpos.mpr (hn _ (neg_nonpos.mpr hr)))
  simp only [Pi.neg_apply, abs_neg] at h
  exact abs_le.mpr ⟨neg_le.mp h, hy.growth_upper hu hT hp⟩

theorem ForcedTrajectory.growth (hy : ForcedTrajectory f u x y) (hu : InputBound u U) (hT : 0 ≤ T)
    (hi : Inward f) (h0 : f 0 = 0) : |y T| ≤ |x| + T*U :=
  (hy.segment hu T).growth hu hT (fun _ => hi.nonpos h0) (fun _ => hi.nonneg h0)

end Rates
