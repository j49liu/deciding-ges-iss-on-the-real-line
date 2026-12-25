import Rates.ForwardCrossing
import Rates.ForcedFlow

/-! Completeness gives arbitrarily long outward crossing certificates. On
a trajectory moving to the right, a truncated reciprocal of the speed gives
an exact time coordinate. Where the field never points right, a single
edge suffices. -/

noncomputable section
namespace Rates.Forward
open Scalar Scalar.Numeric Set Relation Filter MeasureTheory intervalIntegral
open scoped Topology

variable {f y : ℝ → ℝ} {a b T : ℝ}

private theorem positive_path (hf : LocallyLipschitz f) (hy : Trajectory f a y)
    (ha : 0 < f a) (ht : 0 ≤ T) : 0 < f (y T) := by
  by_contra! h
  have hc : ContinuousOn (fun u => f (y u)) (Icc 0 T) :=
    hf.continuous.comp_continuousOn (hy.2.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc
    (show (0:ℝ) ∈ Icc (f (y T)) (f (y 0)) from ⟨h,by rw [hy.1]; exact ha.le⟩)
  have hle := hy.lower hf ha.le le_rfl hy.1.ge hs.1
  have hlt : a < y s := hle.lt_of_ne (fun h => ha.ne' ((congrArg f h).trans he))
  exact (lt_irrefl _ (trajectory_strict (z := fun _ => y s) hf hy (constant_trajectory he) hlt hs.1))

theorem elapsed (hf : LocallyLipschitz f) (hy : Trajectory f a y)
    (ha : 0 < f a) (ht : 0 ≤ T) :
    (∫ x in a..y T, (f x)⁻¹) = T := by
  have hc : ContinuousOn (fun u => f (y u)) (Icc 0 T) :=
    hf.continuous.comp_continuousOn (hy.2.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  let g := fun z => (max (f (y s)) (f z))⁻¹
  have hpos := positive_path hf hy ha hs.1
  have hg : Continuous g := (continuous_const.max hf.continuous).inv₀
    (fun _ => (hpos.trans_le (le_max_left _ _)).ne')
  have he (t : ℝ) (ht' : t ∈ Icc 0 T) : g (y t) = (f (y t))⁻¹ := by
    unfold g; rw [max_eq_right (hmin ht')]
  let G (r : ℝ) := ∫ x in a..r, g x
  have hd (t : ℝ) (ht' : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun u => G (y u)) 1 (Ici 0) t := by
    have hder : HasDerivAt G (g (y t)) (y t) := integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hh := hder.comp_hasDerivWithinAt t (hy.2 t ht'.1)
    rw [he t ht',inv_mul_cancel₀ (positive_path hf hy ha ht'.1).ne'] at hh
    exact hh
  have hI := integral_eq_sub_of_hasDerivAt_of_le (f := fun t => G (y t))
    (f' := fun _ => (1:ℝ)) ht
    (fun t ht => (hd t ht).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Ici_mem_nhds ht.1))
    intervalIntegrable_const
  have hge : EqOn g (fun x => (f x)⁻¹) (uIcc a (y T)) := by
    rw [uIcc_of_le (hy.lower hf ha.le le_rfl hy.1.ge ht)]
    intro x hx
    obtain ⟨t,ht',rfl⟩ := intermediate_value_Icc ht
      (hy.2.continuousOn.mono Icc_subset_Ici_self)
      (show x ∈ Icc (y 0) (y T) by rwa [hy.1])
    exact he t ht'
  rw [← intervalIntegral.integral_congr hge]
  simpa [hy.1,G] using hI.symm

theorem delay_of_time (hf : Continuous f) (n : ℕ) (ha : (n:ℝ) < a) (hab : a ≤ b)
    (hp : ∀ x ∈ Icc a b, 0 < f x) (ht : (n:ℝ) < ∫ x in a..b, (f x)⁻¹) :
    ∃ p q : Node, (n:ℝ) < val p.1 ∧ (n:ℝ) < val q.2 - val p.2 ∧
      ReflTransGen (Edge (-f)) p q := by
  obtain ⟨l,hl,hl'⟩ := rational_between ha
  obtain ⟨r,hr,_⟩ := rational_between (lt_add_one b)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  let g := fun z => (max (f s) (f z))⁻¹
  have hpos := hp s hs
  have hg : Continuous g := (continuous_const.max hf).inv₀
    (fun _ => (hpos.trans_le (le_max_left _ _)).ne')
  have hg' (x : ℝ) : 0 < g x ∧ g x * (-(-f) x) ≤ 1 := by
    have hmp := hpos.trans_le (le_max_left (f s) (f x))
    refine ⟨inv_pos.mpr hmp,?_⟩
    rw [Pi.neg_apply,neg_neg]
    unfold g
    rw [inv_mul_le_iff₀ hmp,mul_one]
    exact le_max_right _ _
  have he : EqOn g (fun x => (f x)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    unfold g
    rw [max_eq_right (hmin hx)]
  rw [← intervalIntegral.integral_congr he] at ht
  have ht' := ht.trans_le (integral_mono_interval hl'.le hab hr.le
    (Eventually.of_forall fun x => (hg' x).1.le) (hg.intervalIntegrable _ _))
  have hlr := hl'.trans (hab.trans_lt hr)
  let ε := ((∫ x in val l..val r, g x) - n) / (2*(val r-val l))
  have heps : 0 < ε := div_pos (sub_pos.mpr ht') (mul_pos (by norm_num) (sub_pos.mpr hlr))
  obtain ⟨t,hc,hh⟩ := chain_approx (f := -f) heps hg.continuousOn (fun x _ => hg' x)
    (l,natQ 0) r le_rfl le_rfl hlr
  have heq : ε*(val r-val l) = ((∫ x in val l..val r, g x) - n)/2 := by
    unfold ε
    have := sub_pos.mpr hlr
    field_simp
  refine ⟨_,_,hl,?_,hc⟩
  dsimp only at hh ⊢
  linarith

theorem delays (hf : LocallyLipschitz f) (h : ForwardComplete f) : Delays f := by
  intro n
  by_cases hp : ∃ x : ℝ, n < x ∧ 0 < f x
  · obtain ⟨a,ha,hfa⟩ := hp
    obtain ⟨y,hy⟩ := h a
    have ht : 0 ≤ (n:ℝ)+1 := by positivity
    have hab := hy.lower hf hfa.le le_rfl hy.1.ge ht
    apply delay_of_time hf.continuous n ha hab
    · intro x hx
      obtain ⟨t,ht',rfl⟩ := intermediate_value_Icc ht
        (hy.2.continuousOn.mono Icc_subset_Ici_self)
        (show x ∈ Icc (y 0) (y (n+1)) by rwa [hy.1])
      exact positive_path hf hy hfa ht'.1
    · rw [elapsed hf hy hfa ht]; linarith
  · push Not at hp
    let p : Node := (natQ (n+1),natQ 0)
    let q : Node := (natQ (n+2),natQ (n+1))
    have h₁ : (n:ℝ) < val p.1 := by simp [p]
    have h₂ : (n:ℝ) < val q.2 - val p.2 := by simp [p,q]
    have h₃ : val p.1 < val q.1 := by simp [p,q]
    have h₄ : val p.2 < val q.2 := by simp [p,q]; positivity
    refine ⟨p,q,h₁,h₂,ReflTransGen.single ⟨h₃,h₄,fun x hx => ?_⟩⟩
    rw [Pi.neg_apply,neg_neg]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₄.le)
      (hp x (h₁.trans_le hx.1))).trans_lt (sub_pos.mpr h₃)

theorem iff_delays (hf : LocallyLipschitz f) :
    ForwardComplete f ↔ Delays f ∧ Delays (reflectField f) := by
  refine ⟨fun h => ⟨delays hf h,delays (locallyLipschitz_reflectField hf) ?_⟩,
    fun h => complete hf h.1 h.2⟩
  intro x
  obtain ⟨y,hy⟩ := h (-x)
  exact ⟨-y,by simpa using hy.reflect⟩

end Rates.Forward
