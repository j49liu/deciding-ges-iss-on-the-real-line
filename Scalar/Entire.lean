import Scalar.Phase
import Scalar.Ring

/-!
# Global attraction for entire fields with a fixed first derivative

This is the hardness construction in Theorem 6.2. The estimate Q(x) > x²
on empty sections of the relation in Section 5 gives the global sign.
The normalization gives derivative −1 and a uniform local decay estimate.
-/

noncomputable section
open Set Real

namespace Scalar

/-- The real restriction of an entire function on the complex plane. -/
def EntireExtension (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F x = (f x : ℂ)

theorem SineRing.entire_diag {ι : Type} {A : ℕ → (ι → ℝ) → ℝ} (hA : SineRing A)
    (e : ℕ) : EntireExtension (fun x ↦ A e (fun _ ↦ x)) := by
  induction hA with
  | const k => exact ⟨fun _ ↦ ((k : ℝ) : ℂ), differentiable_const _, fun _ ↦ rfl⟩
  | param => exact ⟨fun _ ↦ ((e : ℝ) : ℂ), differentiable_const _, fun _ ↦ rfl⟩
  | coord i => exact ⟨id, differentiable_id, fun _ ↦ rfl⟩
  | add _ _ ih ik =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨G,hG,hg⟩ := ik
    exact ⟨F + G, hF.add hG, fun x ↦ by simp [hf, hg]⟩
  | mul _ _ ih ik =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨G,hG,hg⟩ := ik
    exact ⟨F * G, hF.mul hG, fun x ↦ by simp [hf, hg]⟩
  | sin _ ih =>
    obtain ⟨F,hF,hf⟩ := ih
    exact ⟨fun z ↦ Complex.sin (F z), hF.csin, fun x ↦ by simp [hf]⟩

theorem SineRing.analytic_line {A : ℕ → ℝ → ℝ}
    (hA : SineRing (fun e (x : Unit → ℝ) ↦ A e (x ()))) (e : ℕ) :
    AnalyticOnNhd ℝ (A e) univ := by
  intro t _
  have hdiag : AnalyticAt ℝ (fun s : ℝ ↦ fun _ : Unit ↦ s) t :=
    AnalyticAt.pi (f := fun _ ↦ id) (fun _ ↦ analyticAt_id)
  have hh := (hA.analytic e (fun _ ↦ t) (mem_univ _)).comp (f := fun s : ℝ ↦ fun _ : Unit ↦ s) hdiag
  exact hh

/-- A derivative estimate along the solution gives exponential decay,
without differentiating the absolute value at the equilibrium. -/
theorem Trajectory.exp_decay {f γ : ℝ → ℝ} {x c : ℝ} (hγ : Trajectory f x γ)
    (h : ∀ t : ℝ, 0 ≤ t → γ t * (f (γ t) + c * γ t) ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → |γ t| ≤ exp (-c * t) * |x| := by
  let v := fun t : ℝ ↦ (γ t * exp (c * t)) ^ 2
  have hc : ContinuousOn v (Ici 0) :=
    (hγ.2.continuousOn.mul (by fun_prop : ContinuousOn (fun t ↦ exp (c * t)) (Ici 0))).pow 2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt v ((2 * exp (c*t)^2) * (γ t * (f (γ t) + c * γ t))) t := by
    have hder : HasDerivAt γ (f (γ t)) t :=
      (hγ.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hexp := ((hasDerivAt_id' t).const_mul c).exp
    convert (hder.mul hexp).pow 2 using 1
    norm_num
    ring
  have hv : AntitoneOn v (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hc
    · rw [interior_Ici]
      exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h t (le_of_lt ht))
  intro t ht
  have hb := hv (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) ht ht
  have hs : (|γ t| * exp (c * t)) ^ 2 ≤ |x| ^ 2 := by
    simpa [v, hγ.1, mul_pow, sq_abs] using hb
  have hs' := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp hs
  rw [neg_mul, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  exact hs'

/-- Properties of the entire family, with forward existence on the
whole line and the common exponential estimate on the prescribed interval. -/
structure EntireGASFamily (U : ℕ → ℕ → Prop) (F : ℕ → ℝ → ℝ) : Prop where
  ring : SineRing (fun e (x : Unit → ℝ) ↦ F e (x ()))
  analytic : ∀ e, AnalyticOnNhd ℝ (F e) univ
  entire : ∀ e, EntireExtension (F e)
  odd : ∀ e, Function.Odd (F e)
  zero : ∀ e, F e 0 = 0
  deriv : ∀ e, HasDerivAt (F e) (-1) 0
  forward : ∀ e x, ∃ γ, Trajectory (F e) x γ
  decay : ∀ e x γ, |x| ≤ 1 / 2 → Trajectory (F e) x γ →
    ∀ t, 0 ≤ t → |γ t| ≤ exp (-(9 / 16) * t) * |x|
  las : ∀ e, LAS (F e)
  gas_iff : ∀ e, GAS (F e) ↔ ∀ n, ¬ U e n

namespace EntireGASFamily

private def q (Q : ℕ → ℝ → ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  1 + x ^ 2 * (Q e x ^ 2 - 1)

private def field (Q : ℕ → ℝ → ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  -x * q Q e x ^ 2

variable {Q : ℕ → ℝ → ℝ}

private theorem q_sine (hQ : SineRing (fun e (x : Unit → ℝ) ↦ Q e (x ()))) :
    SineRing (fun e (x : Unit → ℝ) ↦ q Q e (x ())) :=
  SineRing.one.add (((SineRing.coord ()).pow 2).mul ((hQ.pow 2).sub SineRing.one))

private theorem field_sine (hQ : SineRing (fun e (x : Unit → ℝ) ↦ Q e (x ()))) :
    SineRing (fun e (x : Unit → ℝ) ↦ field Q e (x ())) :=
  (SineRing.coord ()).neg.mul ((q_sine hQ).pow 2)

private theorem field_deriv (hQ : SineRing (fun e (x : Unit → ℝ) ↦ Q e (x ())))
    (e : ℕ) : HasDerivAt (field Q e) (-1) 0 := by
  have hq := ((q_sine hQ).analytic_line e 0 (mem_univ _)).differentiableAt.hasDerivAt
  have hh := (hasDerivAt_id' (0 : ℝ)).neg.mul (hq.pow 2)
  convert hh using 1
  · rfl
  · simp [q]

private theorem q_bound (Q : ℕ → ℝ → ℝ) (e : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    3 / 4 ≤ q Q e x := by
  have h := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  unfold q
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (Q e x))]

private theorem sign {e : ℕ} {x : ℝ} (hx : x ≠ 0) (hq : 0 < q Q e x) :
    x * field Q e x < 0 := by
  unfold field
  rw [← mul_assoc, mul_neg, ← sq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx)) (by positivity)

private theorem field_trap (Q : ℕ → ℝ → ℝ) (e : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ field Q e (-r) ∧ field Q e r ≤ 0 := by
  unfold field
  rw [neg_neg]
  exact ⟨mul_nonneg hr (sq_nonneg _), mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hr) (sq_nonneg _)⟩

private theorem field_decay {e : ℕ} (hf : LocallyLipschitz (field Q e)) {x : ℝ}
    {γ : ℝ → ℝ} (hx : |x| ≤ 1 / 2) (hγ : Trajectory (field Q e) x γ) :
    ∀ t, 0 ≤ t → |γ t| ≤ exp (-(9 / 16) * t) * |x| := by
  apply hγ.exp_decay
  intro t ht
  obtain ⟨ha, hb⟩ := field_trap Q e (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hy := hγ.confined hf ha hb (abs_le.mp hx) ht
  have hq := q_bound Q e (abs_le.mpr hy)
  have hq' : 9 / 16 ≤ q Q e (γ t) ^ 2 := by nlinarith
  unfold field
  nlinarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg (γ t))]

private theorem field_gas {e : ℕ} (hf : LocallyLipschitz (field Q e))
    (hp : ∀ x, x^2 < Q e x) : GAS (field Q e) := by
  apply (Scalar.gas_iff hf (by simp [field])).mpr
  intro x hx
  apply sign hx
  unfold q
  rcases lt_or_ge (x^2) 1 with h | h
  · nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (Q e x))]
  · have hp' : 1 < Q e x := h.trans_lt (hp x)
    have hsq : 0 < Q e x ^ 2 - 1 := by nlinarith
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg x) hsq.le)

private theorem field_notGas {e : ℕ} (hf : LocallyLipschitz (field Q e))
    (hc : Continuous (q Q e)) {t : ℝ} (ht : 1 < t) (hz : Q e t = 0) :
    ¬ GAS (field Q e) := by
  have hstart : 0 < q Q e 0 := by simp [q]
  have hneg : q Q e t < 0 := by unfold q; rw [hz]; nlinarith
  obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc' (show 0 ≤ t by linarith)
    hc.continuousOn (show 0 ∈ Icc (q Q e t) (q Q e 0) from ⟨hneg.le, hstart.le⟩)
  have hr0 : r ≠ 0 := by rintro rfl; exact hstart.ne' hrq
  intro hgas
  have hin := (Scalar.gas_iff hf (by simp [field])).mp hgas r hr0
  simp [field, hrq] at hin

end EntireGASFamily

open EntireGASFamily in
/-- A fixed entire family whose GAS parameter set is the complement
of the projection of the encoded relation U. -/
theorem entireFamily_of_curve {U : ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ}
    (hQ : SineRing (fun e (x : Unit → ℝ) ↦ Q e (x ())))
    (heven : ∀ e t, Q e (-t) = Q e t)
    (hstrong : ∀ e, (∀ n, ¬U e n) → ∀ t, t^2 < Q e t)
    (hlarge : ∀ e n, U e n → ∃ t, Real.pi * max 1 (n:ℝ) ≤ t ∧ Q e t = 0) :
    ∃ F : ℕ → ℝ → ℝ, EntireGASFamily U F := by
  have hr := field_sine hQ
  have hf : ∀ e, LocallyLipschitz (field Q e) :=
    fun e ↦ (hr.analytic_line e).contDiff.locallyLipschitz
  refine ⟨field Q, hr, hr.analytic_line, hr.entire_diag, ?_, fun e ↦ by simp [field],
    field_deriv hQ, ?_, fun e x γ hx hγ ↦ field_decay (hf e) hx hγ, ?_, ?_⟩
  · intro e x
    simp [field, q, heven]
  · intro e x
    obtain ⟨ha,hb⟩ := field_trap Q e (abs_nonneg x)
    exact exists_trajectory_of_trap (hf e) ha hb (abs_le.mp le_rfl)
  · intro e
    apply (las_iff (hf e) (by simp [field])).mpr
    refine ⟨1 / 2, by norm_num, fun x hne hx ↦ sign hne ?_⟩
    exact lt_of_lt_of_le (by norm_num) (q_bound Q e hx.le)
  · intro e
    refine ⟨fun hgas n hu ↦ ?_, fun hempty ↦ field_gas (hf e) (hstrong e hempty)⟩
    obtain ⟨t, ht, hz⟩ := hlarge e n hu
    have ht' : 1 < t := by
      have h1 : π ≤ π * max 1 (n : ℝ) :=
        le_mul_of_one_le_right pi_pos.le (le_max_left _ _)
      linarith [pi_gt_three]
    exact field_notGas (hf e)
      (continuousOn_univ.mp ((q_sine hQ).analytic_line e).continuousOn) ht' hz hgas

end Scalar
