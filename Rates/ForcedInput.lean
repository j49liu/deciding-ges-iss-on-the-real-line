import Rates.ForcedDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The input primitive and integral formulation of forced trajectories. -/

noncomputable section
namespace Rates
open MeasureTheory Set Filter Scalar
open scoped Topology NNReal

variable {u f y : ℝ → ℝ} {x s t U : ℝ}

@[simp] theorem drive_zero (u : ℝ → ℝ) : drive u 0 = 0 := by simp [drive]

@[simp] theorem drive_const (a t : ℝ) : drive (fun _ => a) t = t * a := by
  simp [drive, intervalIntegral.integral_const, smul_eq_mul]

@[simp] theorem drive_neg (u : ℝ → ℝ) (t : ℝ) : drive (-u) t = -drive u t := by
  simp [drive, intervalIntegral.integral_neg]

theorem InputBound.const (b : ℝ) : InputBound (fun _ => b) |b| :=
  ⟨abs_nonneg _, aestronglyMeasurable_const, Eventually.of_forall fun _ => le_rfl⟩

theorem InputBound.zero : InputBound (fun _ => 0) 0 := by
  simpa using const 0

theorem InputBound.neg (h : InputBound u U) : InputBound (-u) U :=
  ⟨h.1, h.2.1.neg, h.2.2.mono fun _ h => by simpa using h⟩

theorem InputBound.integrable (h : InputBound u U) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable u volume s t := by
  rw [intervalIntegrable_iff]
  have hsub := Measure.restrict_mono_set (volume : Measure ℝ)
    (show uIoc s t ⊆ Ici 0 from fun _ ha => (le_min hs ht).trans ha.1.le)
  apply (integrableOn_const (μ := volume) (C := U) (s := uIoc s t) measure_Ioc_lt_top.ne).mono'
    (h.2.1.mono_measure hsub)
  simpa only [Real.norm_eq_abs] using h.2.2.filter_mono (ae_mono hsub)

theorem InputBound.drive_dist (h : InputBound u U) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |drive u t - drive u s| ≤ U * |t-s| := by
  have hadj : drive u t - drive u s = ∫ v in s..t, u v :=
    sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (h.integrable le_rfl hs) (h.integrable hs ht)).symm
  rw [hadj, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [ae_restrict_iff' measurableSet_Ici |>.mp h.2.2] with z hz hmem
  rw [Real.norm_eq_abs]
  exact hz ((le_min hs ht).trans hmem.1.le)

theorem InputBound.continuous (h : InputBound u U) : ContinuousOn (drive u) (Ici 0) := by
  suffices LipschitzOnWith ⟨U, h.1⟩ (drive u) (Ici 0) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq]
  exact h.drive_dist ht hs

theorem ForcedTrajectory.continuous (hy : ForcedTrajectory f u x y) (hu : InputBound u U) :
    ContinuousOn y (Ici 0) := by
  intro t ht
  simpa only [Pi.add_def, sub_add_cancel] using ((hy.2 t ht).continuousWithinAt.add (hu.continuous t ht))

theorem ForcedTrajectory.neg (hy : ForcedTrajectory f u x y) :
    ForcedTrajectory (reflectField f) (-u) (-x) (-y) := by
  refine ⟨by simp [hy.1], fun t ht => ?_⟩
  simpa [reflectField, drive, intervalIntegral.integral_neg, sub_eq_add_neg, add_comm, Pi.neg_def] using (hy.2 t ht).neg

@[simp] theorem forced_zero_iff :
    ForcedTrajectory f (fun _ => 0) x y ↔ Trajectory f x y := by
  simp [ForcedTrajectory, Trajectory, IsIntegralCurveOn]

theorem forced_hold (f : ℝ → ℝ) (x : ℝ) :
    ForcedTrajectory f (fun _ => -f x) x (fun _ => x) := by
  refine ⟨rfl, fun t ht => ?_⟩
  simpa [sub_eq_add_neg] using
    (((hasDerivAt_id' t).mul_const (f x)).const_add x).hasDerivWithinAt
      (s := Ici (0 : ℝ))


/-- The primitive formulation is exactly the integral equation for a
continuous curve. The integrals exist on each bounded interval. -/
theorem forced_iff_integral (hf : Continuous f) (hu : InputBound u U) :
    ForcedTrajectory f u x y ↔ ContinuousOn y (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → y t = x + ∫ s in (0 : ℝ)..t, (f (y s) + u s) := by
  have hfint (hy : ContinuousOn y (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
      IntervalIntegrable (fun s => f (y s)) volume 0 t :=
    ((hf.comp_continuousOn hy).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  constructor
  · intro h
    have hy := h.continuous hu
    refine ⟨hy, fun t ht => ?_⟩
    have hder : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun r => y r - drive u r) (f (y s)) s :=
      fun s hs => (h.2 s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hc : ContinuousOn (fun r => y r - drive u r) (Icc 0 t) :=
      (hy.sub hu.continuous).mono Icc_subset_Ici_self
    rw [intervalIntegral.integral_add (hfint hy ht) (hu.integrable le_rfl ht),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hder (hfint hy ht),
      h.1, drive_zero]
    unfold drive
    ring
  · rintro ⟨hy, h⟩
    refine ⟨by simpa using h 0 le_rfl, fun t ht => ?_⟩
    let g (s : ℝ) := f (y (max 0 s))
    have hg : Continuous g :=
      (hf.comp_continuousOn hy).comp_continuous
        (continuous_const.max continuous_id') (fun _ => le_max_left (0:ℝ) _)
    have eq (r : ℝ) (hr : 0 ≤ r) :
        y r - drive u r = x + ∫ s in (0 : ℝ)..r, g s := by
      have heq : EqOn (fun s => f (y s)) g (uIcc 0 r) := by
        rw [uIcc_of_le hr]
        intro s hs
        simp [g, max_eq_right hs.1]
      rw [h r hr, intervalIntegral.integral_add (hfint hy hr) (hu.integrable le_rfl hr),
        intervalIntegral.integral_congr heq]
      unfold drive
      ring
    have der := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have he : g t = f (y t) := by simp [g, max_eq_right ht]
    rw [he] at der
    exact (der.const_add x).hasDerivWithinAt.congr eq (eq t ht)

end Rates
