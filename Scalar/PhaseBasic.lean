import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Forward trajectories on the real line

A forward trajectory solves the equation on the closed half-line, with
the right derivative at zero. Stability includes existence for all future
times. This matters for vector fields with finite-time escape.
-/

open Filter Set
open scoped Topology NNReal

namespace Scalar

variable {f : ℝ → ℝ} {x a b t s : ℝ} {γ : ℝ → ℝ}

/-- A solution on all nonnegative times. -/
def Trajectory (f : ℝ → ℝ) (x : ℝ) (γ : ℝ → ℝ) : Prop :=
  γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)

/-- Lyapunov stability at zero, with forward existence. -/
def LS (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, |x| < δ → (∃ γ, Trajectory f x γ) ∧
      ∀ γ, Trajectory f x γ → ∀ t, 0 ≤ t → |γ t| < ε

/-- Region of attraction of zero. For locally Lipschitz fields the
convergence test is independent of the choice of solution. -/
def Basin (f : ℝ → ℝ) : Set ℝ :=
  {x | ∃ γ, Trajectory f x γ ∧ Tendsto γ atTop (𝓝 0)}

def LAS (f : ℝ → ℝ) : Prop :=
  LS f ∧ ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r → x ∈ Basin f

def GAS (f : ℝ → ℝ) : Prop := LS f ∧ ∀ x, x ∈ Basin f

def Isolated (f : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x, x ≠ 0 → |x| < r → f x ≠ 0

/-- Conjugation of the field by the coordinate change y = -x. -/
def reflectField (f : ℝ → ℝ) (x : ℝ) : ℝ := - f (-x)

theorem locallyLipschitz_reflectField (hf : LocallyLipschitz f) :
    LocallyLipschitz (reflectField f) :=
  (hf.comp (LocallyLipschitz.id.neg)).neg

theorem Trajectory.reflect (h : Trajectory f x γ) :
    Trajectory (reflectField f) (-x) (-γ) := by
  refine ⟨by simp [h.1], fun t ht ↦ ?_⟩
  simpa [reflectField] using (h.2 t ht).neg

/-!
The next lemma specializes the interval patching construction of
`HGAS.exists_global_integralCurve_of_lipschitz_bounded` in
`gas_decidability/lean/HGAS/Dynamics/ForwardCompleteness.lean`.
-/
private theorem globalCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) {K L : ℝ≥0} (hK : LipschitzWith K f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurve γ (fun _ ↦ f) := by
  have hlocal : ∀ a : ℝ, 0 < a → ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-a) a,
        HasDerivWithinAt γ (f (γ t)) (Icc (-a) a) t := by
    intro a ha
    let t₀ : Icc (-a) a := ⟨0, by constructor <;> linarith⟩
    let A : ℝ≥0 := L * ⟨a, ha.le⟩
    have hPL : IsPicardLindelof (fun _ ↦ f) t₀ x₀ A 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x hx
        exact hL x
      · exact hK.lipschitzOnWith
      · change (L : ℝ) * max (a - 0) (0 - -a) ≤ (A : ℝ) - 0
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        rfl
    simpa [t₀] using hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let localCurve : ℝ → ℝ → E := fun a ↦
    if ha : 0 < a then Classical.choose (hlocal a ha) else fun _ ↦ x₀
  have localCurve_zero (a : ℝ) (ha : 0 < a) : localCurve a 0 = x₀ := by
    simp only [localCurve, dite_eq_left ha]
    exact (Classical.choose_spec (hlocal a ha)).1
  have localCurve_deriv (a : ℝ) (ha : 0 < a) :
      ∀ t ∈ Icc (-a) a,
        HasDerivWithinAt (localCurve a) (f (localCurve a t))
          (Icc (-a) a) t := by
    simp only [localCurve, dite_eq_left ha]
    exact (Classical.choose_spec (hlocal a ha)).2
  have localCurve_deriv_open (a : ℝ) (ha : 0 < a) :
      ∀ t ∈ Ioo (-a) a,
        HasDerivAt (localCurve a) (f (localCurve a t)) t := by
    intro t ht
    exact (localCurve_deriv a ha t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have localCurve_compatible {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      EqOn (localCurve a) (localCurve b) (Ioo (-a) a) := by
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ ↦ f) (s := fun _ ↦ (univ : Set E))
      (K := K) (t₀ := 0)
    · intro t ht
      exact hK.lipschitzOnWith
    · exact ⟨by linarith, ha⟩
    · intro t ht
      exact ⟨localCurve_deriv_open a ha t ht, mem_univ _⟩
    · intro t ht
      have htb : t ∈ Ioo (-b) b :=
        ⟨lt_of_le_of_lt (neg_le_neg hab) ht.1, lt_of_lt_of_le ht.2 hab⟩
      exact
        ⟨localCurve_deriv_open b (lt_of_lt_of_le ha hab) t htb, mem_univ _⟩
    · rw [localCurve_zero a ha,
        localCurve_zero b (lt_of_lt_of_le ha hab)]
  let γ : ℝ → E := fun t ↦ localCurve (|t| + 1) t
  refine ⟨γ, by simp [γ, localCurve_zero], ?_⟩
  intro t
  let a : ℝ := |t| + 1
  have ha : 0 < a := by positivity
  have ht : t ∈ Ioo (-a) a := by
    rw [mem_Ioo, ← abs_lt]
    exact lt_add_one |t|
  have heq : γ =ᶠ[𝓝 t] localCurve a := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo (-a) a, Ioo_mem_nhds ht.1 ht.2, ?_⟩
    intro s hs
    change localCurve (|s| + 1) s = localCurve a s
    by_cases hle : |s| + 1 ≤ a
    · exact localCurve_compatible (by positivity) hle
        (by rw [mem_Ioo, ← abs_lt]; exact lt_add_one |s|)
    · exact (localCurve_compatible ha (le_of_not_ge hle)
        (by simpa [abs_lt] using hs)).symm
  exact (localCurve_deriv_open a ha t ht).congr_of_eventuallyEq heq

/-- Two forward trajectories that meet at time s agree thereafter. -/
theorem Trajectory.agree_after (hγ : Trajectory f x γ) {y : ℝ} {η : ℝ → ℝ}
    (hη : Trajectory f y η) (hf : LocallyLipschitz f) (hs : 0 ≤ s)
    (he : γ s = η s) (ht : s ≤ t) : γ t = η t := by
  have hcγ : ContinuousOn γ (Icc s t) :=
    hγ.2.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hcη : ContinuousOn η (Icc s t) :=
    hη.2.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  let S := γ '' Icc s t ∪ η '' Icc s t
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hcγ).union
    (isCompact_Icc.image_of_continuousOn hcη)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitzOn
  have hlocal : ∀ {z : ℝ} {u : ℝ → ℝ}, Trajectory f z u →
      ∀ r ∈ Ico s t, HasDerivWithinAt u (f (u r)) (Ici r) r :=
    fun {_ _} h r hr ↦ (h.2 r (hs.trans hr.1)).mono (Ici_subset_Ici.mpr (hs.trans hr.1))
  have h := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ f) (s := fun _ ↦ S) (K := K) (fun _ _ ↦ hK)
    hcγ (hlocal hγ) (fun r hr ↦ Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩)
    hcη (hlocal hη) (fun r hr ↦ Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩) he
  exact h (right_mem_Icc.mpr ht)

theorem Trajectory.unique (hγ : Trajectory f x γ) {η : ℝ → ℝ}
    (hη : Trajectory f x η) (hf : LocallyLipschitz f) : EqOn γ η (Ici 0) :=
  fun _ ht ↦ hγ.agree_after hη hf le_rfl (hγ.1.trans hη.1.symm) ht

theorem constant_trajectory (ha : f a = 0) : Trajectory f a (fun _ ↦ a) := by
  refine ⟨rfl, fun u _ ↦ ?_⟩
  simpa [ha] using (hasDerivAt_const u a).hasDerivWithinAt (s := Ici (0 : ℝ))

/-- A lower barrier can be a zero of the field or a point at which
the field points strictly to the right. -/
theorem Trajectory.lower (hγ : Trajectory f x γ) (hf : LocallyLipschitz f)
    (ha : 0 ≤ f a) (hs : 0 ≤ s) (hstart : a ≤ γ s) (ht : s ≤ t) : a ≤ γ t := by
  let S := γ ⁻¹' Ici a
  have hc : ContinuousOn γ (Icc s t) :=
    hγ.2.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hclosed : IsClosed (S ∩ Icc s t) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  suffices h : Icc s t ⊆ S from h (right_mem_Icc.mpr ht)
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart
  rintro u ⟨hu, hsu, hut⟩
  have hu0 := hs.trans hsu
  have hderiv : HasDerivWithinAt γ (f (γ u)) (Ioi u) u :=
    (hγ.2 u hu0).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hu0))
  change a ≤ γ u at hu
  rcases hu.eq_or_lt with he | hlt
  · rcases ha.eq_or_lt with hz | hpos
    · filter_upwards [Ioc_mem_nhdsGT hut] with r hr
      exact le_of_eq (hγ.agree_after (constant_trajectory hz.symm) hf hu0 he.symm
        hr.1.le).symm
    · have hd := (hasDerivWithinAt_iff_tendsto_slope' (show u ∉ Ioi u by simp)).mp hderiv
      rw [he] at hpos
      filter_upwards [hd.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with r hr hru
      change 0 < slope γ u r at hr
      rw [slope_def_field] at hr
      exact hu.trans (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hru)).mp hr)).le
  · exact hderiv.continuousWithinAt (Ici_mem_nhds hlt)

theorem Trajectory.upper (hγ : Trajectory f x γ) (hf : LocallyLipschitz f)
    (hb : f b ≤ 0) (hs : 0 ≤ s) (hstart : γ s ≤ b) (ht : s ≤ t) : γ t ≤ b := by
  have h := hγ.reflect.lower (locallyLipschitz_reflectField hf) (a := -b)
    (by simpa [reflectField]) hs (neg_le_neg hstart) ht
  exact neg_le_neg_iff.mp h

theorem Trajectory.confined (hγ : Trajectory f x γ) (hf : LocallyLipschitz f)
    (ha : 0 ≤ f a) (hb : f b ≤ 0) (hx : x ∈ Icc a b) (ht : 0 ≤ t) : γ t ∈ Icc a b :=
  ⟨hγ.lower hf ha le_rfl (hγ.1.symm ▸ hx.1) ht,
    hγ.upper hf hb le_rfl (hγ.1.symm ▸ hx.2) ht⟩

/-- Clamp the argument to [a,b] to obtain a bounded, globally Lipschitz
field. The barrier lemma keeps its solution in the interval, so the
solution also solves the original equation. -/
theorem exists_trajectory_of_trap (hf : LocallyLipschitz f) (ha : 0 ≤ f a)
    (hb : f b ≤ 0) (hx : x ∈ Icc a b) : ∃ γ, Trajectory f x γ := by
  have hab := hx.1.trans hx.2
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := a) (b := b)) hf.locallyLipschitzOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  let g : ℝ → ℝ := fun z ↦ f (projIcc a b hab z)
  have hgeq : EqOn g f (Icc a b) := by
    intro z hz
    simp [g, projIcc_of_mem hab hz]
  have hg : LipschitzWith (K * 1) g := hK.to_restrict.comp (LipschitzWith.projIcc hab)
  obtain ⟨γ, hγ0, hsol⟩ := globalCurve g (L := ⟨C, (norm_nonneg _).trans (hC x hx)⟩)
    hg (fun z ↦ hC _ (projIcc a b hab z).2) x
  have hγ : Trajectory g x γ := ⟨hγ0, hsol.isIntegralCurveOn _⟩
  have ha' : 0 ≤ g a := (hgeq (left_mem_Icc.mpr hab)).symm ▸ ha
  have hb' : g b ≤ 0 := (hgeq (right_mem_Icc.mpr hab)).symm ▸ hb
  refine ⟨γ, hγ0, fun t ht ↦ ?_⟩
  have H : HasDerivWithinAt γ (g (γ t)) (Ici 0) t := hγ.2 t ht
  rw [hgeq (hγ.confined hg.locallyLipschitz ha' hb' hx ht)] at H
  exact H

end Scalar
