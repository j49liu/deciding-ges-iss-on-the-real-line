import Rates.ForcedCompare

/-!
# Forward existence for bounded inputs

Picard–Lindelöf applies to the state after subtraction of the input
primitive. The scalar growth bound lets us remove a truncation of the
field separately on each bounded time interval.
-/

noncomputable section
namespace Rates
open MeasureTheory Set Filter Scalar
open scoped Topology NNReal

variable {u f : ℝ → ℝ} {T U : ℝ}

private theorem within_Icc {t : ℝ} (ht : t < T) : Icc 0 T ∈ 𝓝[Ici 0] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
    with r hr hr' using ⟨hr, le_of_lt hr'⟩

private theorem exists_segment_bounded (hu : InputBound u U) (x : ℝ)
    {K L : ℝ≥0} (hf : LipschitzWith K f) (hL : ∀ r : ℝ, ‖f r‖ ≤ L)
    (hT : 0 ≤ T) : ∃ y, Segment f u x y T := by
  let t₀ : Icc 0 T := ⟨0, le_rfl, hT⟩
  let A : ℝ≥0 := L * ⟨T, hT⟩
  have hPL : IsPicardLindelof (fun t z => f (z + drive u t)) t₀ x A 0 L K := by
    constructor
    · intro t _
      exact LipschitzOnWith.of_dist_le_mul fun r _ s _ => by
        simpa only [dist_add_right] using hf.dist_le_mul (r + drive u t) (s + drive u t)
    · intro z _
      exact hf.continuous.comp_continuousOn
        (continuousOn_const.add (hu.continuous.mono Icc_subset_Ici_self))
    · exact fun t _ z _ => hL _
    · change (L : ℝ) * max (T - 0) (0 - 0) ≤ (A : ℝ) - 0
      simp [A, max_eq_left hT]
      rfl
  obtain ⟨z, h0, hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change z 0 = x at h0
  refine ⟨fun r => z r + drive u r, by simp [h0], ?_, fun t ht => ?_⟩
  · exact ContinuousOn.add (fun r hr => (hd r hr).continuousWithinAt)
      (hu.continuous.mono Icc_subset_Ici_self)
  · simpa only [add_sub_cancel_right] using
      (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (within_Icc ht.2)

theorem exists_segment (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hu : InputBound u U) (x : ℝ) (hT : 0 ≤ T) : ∃ y, Segment f u x y T := by
  let M := |x| + T * U
  have hm : 0 ≤ M := add_nonneg (abs_nonneg _) (mul_nonneg hT hu.1)
  have hM : -M ≤ M := (neg_nonpos.mpr hm).trans hm
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -M) (b := M)) hf.locallyLipschitzOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  let g : ℝ → ℝ := fun z => f (projIcc (-M) M hM z)
  have hg : LipschitzWith (K * 1) g := hK.to_restrict.comp (LipschitzWith.projIcc hM)
  have mem : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hm, hm⟩
  have hp (z : ℝ) (hz : 0 ≤ z) : g z ≤ 0 := by
    apply hi.nonpos h0
    have hz' := monotone_projIcc hM hz
    rw [projIcc_of_mem hM mem] at hz'
    exact hz'
  have hn (z : ℝ) (hz : z ≤ 0) : 0 ≤ g z := by
    apply hi.nonneg h0
    have hz' := monotone_projIcc hM hz
    rw [projIcc_of_mem hM mem] at hz'
    exact hz'
  obtain ⟨y, hy⟩ := exists_segment_bounded hu x (L := ⟨C, (norm_nonneg _).trans (hC 0 mem)⟩)
    hg (fun z => hC _ (projIcc (-M) M hM z).2) hT
  refine ⟨y, hy.1, hy.2.1, fun t ht => ?_⟩
  have hbound : |y t| ≤ M := ((hy.mono ht.2.le).growth hu ht.1 hp hn).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2.le hu.1))
  simpa [g, projIcc_of_mem hM (abs_le.mp hbound)] using hy.2.2 t ht

/-- Every inward field with an equilibrium at zero is forward complete
for bounded additive inputs. -/
theorem exists_forced (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hu : InputBound u U) (x : ℝ) : ∃ y, ForcedTrajectory f u x y := by
  choose z hz using fun a : ℝ => exists_segment hf h0 hi hu x (abs_nonneg a)
  let y (t : ℝ) := z (|t|+1) t
  have heq (a : ℝ) : EqOn y (z a) (Icc 0 |a|) := by
    intro t ht
    let b := |t| + 1
    have htb : t ∈ Icc 0 |b| := ⟨ht.1, ((le_abs_self t).trans (lt_add_one _).le).trans
      (le_abs_self b)⟩
    rcases le_total |a| |b| with h|h
    · exact ((hz b).mono h).unique (hz a) hf ht
    · exact (hz b).unique ((hz a).mono h) hf htb
  refine ⟨y, (heq 0 (by simp)).trans (hz 0).1, fun t ht => ?_⟩
  let a := t+1
  have hta : t < |a| := (lt_add_one _).trans_le (le_abs_self a)
  have he := heq a (show t ∈ Icc 0 |a| from ⟨ht, hta.le⟩)
  rw [he]
  apply ((hz a).2.2 t ⟨ht, hta⟩).congr_of_eventuallyEq _ (by rw [he])
  filter_upwards [within_Icc hta] with r hr using congrArg (· - drive u r) (heq a hr)


/-- Solve a clamped equation on a slightly longer time interval. -/
private theorem clamped (hf : LocallyLipschitz f) (hu : InputBound u U)
    (x : ℝ) (hT : 0 ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    ∃ g z, LocallyLipschitz g ∧ (∀ r : ℝ, |r| ≤ R+1 → g r = f r) ∧
      Segment g u x z (T+1) := by
  let M := R+1
  have hm : 0 ≤ M := by unfold M; positivity
  have hM : -M ≤ M := (neg_nonpos.mpr hm).trans hm
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -M) (b := M)) hf.locallyLipschitzOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  let g : ℝ → ℝ := fun z => f (projIcc (-M) M hM z)
  have hg : LipschitzWith (K * 1) g := hK.to_restrict.comp (LipschitzWith.projIcc hM)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨neg_nonpos.mpr hm,hm⟩)
  obtain ⟨z,hz⟩ := exists_segment_bounded hu x (L := ⟨C,hC0⟩)
    hg (fun r => hC _ (projIcc (-M) M hM r).2) (by positivity : 0 ≤ T+1)
  exact ⟨g,z,hg.locallyLipschitz,fun r hr => by simp [g,projIcc_of_mem hM (abs_le.mp hr)],hz⟩

private theorem release {g z : ℝ → ℝ} {x R : ℝ} (hT : 0 ≤ T)
    (he : ∀ r : ℝ, |r| ≤ R+1 → g r = f r)
    (hz : Segment g u x z (T+1)) (hb : ∀ t ∈ Icc 0 T, |z t| ≤ R) :
    ∃ S > T, Segment f u x z S := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (hz.2.1 T ⟨hT,(lt_add_one _).le⟩) 1 one_pos
  let S := T + min 1 (δ/2)
  have hs : T < S := lt_add_of_pos_right _ (lt_min one_pos (half_pos hδ))
  have hs' : S ≤ T+1 := add_le_add le_rfl (min_le_left _ _)
  have hseg := hz.mono hs'
  refine ⟨S,hs,hseg.1,hseg.2.1,fun t ht => ?_⟩
  have hle : |z t| ≤ R+1 := by
    rcases le_total t T with h|h
    · exact (hb t ⟨ht.1,h⟩).trans (lt_add_one _).le
    have ht' : dist t T < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
      have hS : S ≤ T+δ/2 := add_le_add le_rfl (min_le_right _ _)
      linarith [ht.2]
    have hdist := hd (show t ∈ Icc 0 (T+1) from ⟨ht.1,ht.2.le.trans hs'⟩) ht'
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (z t) (z T),hb T (right_mem_Icc.mpr hT)]
  rw [← he _ hle]
  exact hseg.2.2 t ht

theorem exists_local_forced (hf : LocallyLipschitz f) (hu : InputBound u U) (x : ℝ) :
    ∃ S > 0, ∃ z, Segment f u x z S := by
  obtain ⟨g,z,_,he,hz⟩ := clamped hf hu x le_rfl (abs_nonneg x)
  obtain ⟨S,hS,hs⟩ := release le_rfl he hz (by simp [hz.1])
  exact ⟨S,hS,z,hs⟩

/-- A solution on a half-open interval cannot cease to exist at finite
time while remaining in a bounded set. -/
theorem continue_forced (hf : LocallyLipschitz f) (hu : InputBound u U)
    {x R : ℝ} {y : ℝ → ℝ} (hT : 0 < T) (hy0 : y 0 = x)
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => y s - drive u s) (f (y t)) (Ici 0) t)
    (hb : ∀ t ∈ Ico 0 T, |y t| ≤ R) :
    ∃ S > T, ∃ z, Segment f u x z S ∧ EqOn y z (Ico 0 T) := by
  obtain ⟨g,z,hg,he,hz⟩ := clamped hf hu x hT.le ((abs_nonneg _).trans (hb 0 ⟨le_rfl,hT⟩))
  have agree : EqOn y z (Ico 0 T) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
    have hseg : Segment g u x y t := by
      refine ⟨hy0,fun s hs => ?_,fun s hs => ?_⟩
      · have hc := (hy s (hsub hs)).continuousWithinAt.add (hu.continuous s hs.1)
        simpa only [Pi.add_def,sub_add_cancel] using hc.mono Icc_subset_Ici_self
      · have hmem := hsub (Ico_subset_Icc_self hs)
        rw [he _ ((hb s hmem).trans (lt_add_one _).le)]
        exact hy s hmem
    exact hseg.unique (hz.mono (ht.2.le.trans (lt_add_one _).le)) hg (right_mem_Icc.mpr ht.1)
  have hc := (hz.mono (lt_add_one T).le).2.1.abs
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := R))
  have hsub : Ico 0 T ⊆ Icc 0 T ∩ (fun t => |z t|) ⁻¹' Iic R := by
    intro t ht
    exact ⟨Ico_subset_Icc_self ht,by change |z t| ≤ R; rw [← agree ht]; exact hb _ ht⟩
  have hsub' := hclosed.closure_subset_iff.mpr hsub
  rw [closure_Ico hT.ne] at hsub'
  obtain ⟨S,hS,hs⟩ := release hT.le he hz (fun _ ht => (hsub' ht).2)
  exact ⟨S,hS,z,hs,agree⟩

end Rates
