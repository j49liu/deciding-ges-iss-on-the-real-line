import Rates.ForcedCompare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolutely continuous solutions and finite input horizons

The primitive formulation agrees with the usual Carathéodory definition.
A gain estimate for all globally bounded inputs also holds with a bound
on the input up to the time of observation.
-/

noncomputable section
namespace Rates
open MeasureTheory Set Filter
open scoped Topology

variable {u f y γ : ℝ → ℝ} {x T U V : ℝ}

def Caratheodory (f u : ℝ → ℝ) (x : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = x ∧ (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval y 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt y (f (y t) + u t) t

theorem forced_iff_caratheodory (hf : Continuous f) (hu : InputBound u U) :
    ForcedTrajectory f u x y ↔ Caratheodory f u x y := by
  constructor
  · intro hy
    obtain ⟨hc,he⟩ := (forced_iff_integral hf hu).mp hy
    refine ⟨hy.1,fun T hT => ?_, ?_⟩
    · have hi : IntervalIntegrable (fun r => f (y r) + u r) volume 0 T :=
        (((hf.comp_continuousOn hc).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable).add
          (hu.integrable le_rfl hT)
      have ha := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
      have hconst : AbsolutelyContinuousOnInterval (fun _ => x) 0 T :=
        (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
      apply (hconst.add ha).congr
      rw [uIcc_of_le hT]
      exact fun r hr => (he r hr.1).symm
    · rw [ae_restrict_iff' measurableSet_Ici]
      have ha : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ uIcc (0:ℝ) n → HasDerivAt (drive u) (u t) t := by
        apply ae_all_iff.mpr
        intro n
        filter_upwards [(hu.integrable le_rfl (Nat.cast_nonneg n)).ae_hasDerivAt_integral]
          with t ht ht' using ht ht' 0 (by simp)
      filter_upwards [ha, volume.ae_ne (0 : ℝ)] with t ht htne ht0
      obtain ⟨n,hn⟩ := exists_nat_gt t
      have hdr := ht n (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨ht0, hn.le⟩)
      have hder := (hy.2 t ht0).hasDerivAt (Ici_mem_nhds (lt_of_le_of_ne ht0 htne.symm))
      simpa only [Pi.add_def, sub_add_cancel] using hder.add hdr
  · rintro ⟨hy0,hac,ha⟩
    apply (forced_iff_integral hf hu).mpr
    constructor
    · intro t ht
      have hT : 0 ≤ t+1 := le_trans ht (lt_add_one _).le
      have hc := (hac _ hT).continuousOn
      rw [uIcc_of_le hT] at hc
      apply (hc t ⟨ht,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
        with r hr hr' using ⟨hr,le_of_lt hr'⟩
    · intro T hT
      have hder : (∫ s in (0:ℝ)..T, f (y s) + u s) = ∫ s in (0:ℝ)..T, deriv y s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp ha] with s hs hs'
        rw [uIoc_of_le hT] at hs'
        exact (hs hs'.1.le).deriv.symm
      rw [hder,(hac _ hT).integral_deriv_eq_sub,hy0]
      ring


theorem ForcedEstimate.on_interval {β : ℝ → ℝ → ℝ} (he : ForcedEstimate f β γ)
    (hf : LocallyLipschitz f) (hu : InputBound u U) (hy : ForcedTrajectory f u x y)
    (hT : 0 ≤ T) (hV : 0 ≤ V) (hv : ∀ᵐ t ∂volume.restrict (Icc 0 T), |u t| ≤ V) :
    |y T| ≤ β |x| T + γ V := by
  let v := (Icc 0 T).indicator u
  have hb : InputBound v V := by
    refine ⟨hV, hu.2.1.indicator measurableSet_Icc, (ae_restrict_iff' measurableSet_Ici).mpr ?_⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hv] with t ht _
    by_cases hmem : t ∈ Icc 0 T
    · simpa [v,hmem] using ht hmem
    · simpa [v,hmem] using hV
  obtain ⟨⟨z,hz⟩,hest⟩ := he v V hb x
  have hd : EqOn (drive v) (drive u) (Icc 0 T) := by
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => indicator_of_mem (show s ∈ Icc 0 T from ⟨hs.1,hs.2.trans ht.2⟩) _
  have hs : Segment f v x y T := by
    refine ⟨hy.1,(hy.continuous hu).mono Icc_subset_Ici_self,fun t ht => ?_⟩
    apply (hy.2 t ht.1).congr_of_eventuallyEq _ (by rw [hd (Ico_subset_Icc_self ht)])
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hs' using congrArg (y s - ·) (hd ⟨hs,le_of_lt hs'⟩)
  rw [hs.unique (hz.segment hb T) hf (right_mem_Icc.mpr hT)]
  exact hest _ hz T hT


/-- Essential supremum on the time half-line, used for L∞ inputs. -/
def inputNorm (u : ℝ → ℝ) : ℝ :=
  (eLpNorm u ⊤ (volume.restrict (Ici 0))).toReal

theorem InputBound.memLp (hu : InputBound u U) :
    MemLp u ⊤ (volume.restrict (Ici 0)) :=
  memLp_top_of_bound hu.2.1 U (by simpa only [Real.norm_eq_abs] using hu.2.2)

theorem InputBound.minimal (hu : InputBound u U) : inputNorm u ≤ U := by
  rw [inputNorm, eLpNorm_exponent_top hu.2.1]
  have h := eLpNormEssSup_le_of_ae_bound (f := u) (C := U) (μ := volume.restrict (Ici 0))
    (by simpa only [Real.norm_eq_abs] using hu.2.2)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hu.1).le

theorem bound_inputNorm (hu : MemLp u ⊤ (volume.restrict (Ici 0))) :
    InputBound u (inputNorm u) := by
  refine ⟨ENNReal.toReal_nonneg, hu.aestronglyMeasurable, ?_⟩
  have hfin := hu.ne
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at hfin
  rw [inputNorm, eLpNorm_exponent_top hu.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Ici 0))] with t ht
  simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hfin ht

/-- The quantified essential bounds used throughout the development are
equivalent to the conventional estimate at the L∞ norm. -/
theorem forcedEstimate_iff_norm {β : ℝ → ℝ → ℝ} (hf : Continuous f) (hg : KInf γ) :
    ForcedEstimate f β γ ↔ ∀ u : ℝ → ℝ, MemLp u ⊤ (volume.restrict (Ici 0)) → ∀ x,
      (∃ y, Caratheodory f u x y) ∧
      ∀ y, Caratheodory f u x y → ∀ t : ℝ, 0 ≤ t → |y t| ≤ β |x| t + γ (inputNorm u) := by
  constructor
  · intro he u hu x
    simpa only [forced_iff_caratheodory hf (bound_inputNorm hu)] using he _ _ (bound_inputNorm hu) x
  · intro he u U hu x
    obtain ⟨⟨y,hy⟩,hb⟩ := he u hu.memLp x
    refine ⟨⟨y,(forced_iff_caratheodory hf hu).mpr hy⟩, fun z hz t ht => ?_⟩
    exact (hb _ ((forced_iff_caratheodory hf hu).mp hz) t ht).trans (add_le_add le_rfl
      (hg.2.2.1.monotoneOn (bound_inputNorm hu.memLp).1 hu.1 hu.minimal))

end Rates
