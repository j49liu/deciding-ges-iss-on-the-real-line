import Rates.ForcedExist
import Rates.Transit

/-! # Necessary conditions for input-to-state stability -/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology

variable {f γ : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {K c U : ℝ}

theorem KInf.nonneg (hg : KInf γ) (hU : 0 ≤ U) : 0 ≤ γ U := by
  simpa [hg.1] using (hg.2.2.1.monotoneOn (mem_Ici.mpr le_rfl) hU hU)

theorem KInf.linear (hc : 0 < c) : KInf (fun U => c * U) :=
  ⟨mul_zero _, by fun_prop, (strictMono_id.const_mul hc).strictMonoOn _,
    tendsto_id.const_mul_atTop hc⟩

theorem KL.exp (hK : 0 < K) (hc : 0 < c) :
    KL (fun r t => K * Real.exp (-c * t) * r) := by
  refine ⟨by fun_prop, fun t _ => ⟨mul_zero _, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · exact (strictMono_id.const_mul (show 0 < K * Real.exp (-c * t) by positivity)).strictMonoOn _
  · intro s _ t _ hst
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst (neg_neg_of_pos hc))) hK) hr
  · have hlim : Tendsto (fun t : ℝ => -c*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_exp_atBot.comp hlim).const_mul K).mul_const r

theorem KL.decay (h : KL β) {r : ℝ} (hr : 0 ≤ r) : Tendsto (β r) atTop (𝓝 0) := by
  rcases hr.eq_or_lt with h0|hp
  · rw [← h0]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
      fun t ht => (h.2.1 t ht).1.symm)
  · exact (h.2.2 r hp).2

/-- A constant input that holds the state at x tests every ISS gain. -/
theorem Gain.hold (h : Gain f γ) (x : ℝ) : |x| ≤ γ |f x| := by
  obtain ⟨β, hb, he⟩ := h.2
  have lim := (hb.decay (abs_nonneg x)).add_const (γ |f x|)
  rw [zero_add] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [abs_neg] using
    (he _ _ (InputBound.const (-f x)) x).2 _ (forced_hold f x) t ht

theorem Gain.inward (h : Gain f γ) (hf : LocallyLipschitz f) (h0 : f 0 = 0) : Inward f := by
  intro x hx
  obtain ⟨β, hb, he⟩ := h.2
  obtain ⟨⟨y, hy⟩, hbound⟩ := he _ _ InputBound.zero x
  apply sign_of_mem_basin hf h0 _ hx
  refine ⟨y, forced_zero_iff.mp hy, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ (hb.decay (abs_nonneg x))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [h.1.1, add_zero] using hbound _ hy t ht

theorem Gain.proper (h : Gain f γ) : ProperForce f := by
  intro M
  obtain ⟨R, hR⟩ := exists_nat_gt (γ M)
  refine ⟨R, fun x hx => ?_⟩
  by_contra! hlt
  have hlt' := h.1.2.2.1 (abs_nonneg (f x)) (mem_Ici.mpr (Nat.cast_nonneg M)) hlt
  exact (hR.trans_le hx).not_ge ((h.hold x).trans hlt'.le)

end Rates
