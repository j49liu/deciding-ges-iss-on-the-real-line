import Rates.ForcedMinorant
import Rates.ForcedLinear
import Rates.ForcedAC

/-!
# Constant inputs for exponentially stable dynamics

Exponential decay implies that on every tail the inward speed exceeds
any prescribed level somewhere. These points give barriers for bounded
inputs. A compactness condition on the equilibria for each integer
input then characterizes ISS.
-/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology

variable {f u y : ℝ → ℝ} {K c U x : ℝ}

theorem Estimate.unbounded_speed (he : Estimate f K c) (hf : LocallyLipschitz f)
    (h0 : f 0 = 0) (hc : 0 < c) (R M : ℝ) : ∃ b ≥ R, f b + M < 0 := by
  by_contra! h
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let L := max C M
  have hbound (r : ℝ) (hr : 0 ≤ r) : 0 ≤ f r + L := by
    rcases le_total r R with h'|h'
    · have hc' := hC r ⟨hr,h'⟩
      rw [Real.norm_eq_abs] at hc'
      linarith [(abs_le.mp hc').1, show C ≤ L from le_max_left _ _]
    · linarith [h r h', show M ≤ L from le_max_right _ _]
  have hlim : Tendsto (fun t : ℝ => -c*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have hs := ((tendsto_exp_atBot.comp hlim).const_mul K).eventually
    (gt_mem_nhds (show K*0 < 1/2 by linarith))
  obtain ⟨T,hT,hT'⟩ := (hs.and (eventually_ge_atTop (0:ℝ))).exists
  change K * exp (-c*T) < 1/2 at hT
  let a := 2 * |L*T| + 1
  have ha : 0 < a := by positivity
  obtain ⟨z,hz⟩ := he.1 a
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r => z r + L*r) (f (z t) + L) t := by
    simpa [Pi.add_def] using ((hz.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)).add
      ((hasDerivAt_id' t).const_mul L)
  have hmono : MonotoneOn (fun r => z r + L*r) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (hz.2.continuousOn.add (by fun_prop))
      (fun t ht => (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t ht).deriv]
    exact hbound _ (hz.lower hf h0.ge le_rfl (by rw [hz.1]; exact ha.le) ht.le)
  have hle : a ≤ z T + L*T := by
    simpa [hz.1] using hmono (mem_Ici.mpr le_rfl) hT' hT'
  have hest := (le_abs_self _).trans (he.2 _ _ hz T hT')
  rw [abs_of_pos ha] at hest
  have hhalf := hest.trans_lt (mul_lt_mul_of_pos_right hT ha)
  unfold a at hle hhalf
  linarith [le_abs_self (L*T)]

theorem GES.bounded_input (he : GES f) (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hu : InputBound u U) (x : ℝ) : ∃ R : ℝ, ∀ y, ForcedTrajectory f u x y →
      ∀ t : ℝ, 0 ≤ t → |y t| ≤ R := by
  obtain ⟨K,c,_,hc,he⟩ := he
  obtain ⟨b,hb,hbf⟩ := he.unbounded_speed hf h0 hc x U
  have hrf := locallyLipschitz_reflectField hf
  obtain ⟨a,ha,haf⟩ := he.reflect.unbounded_speed hrf (by simp [reflectField,h0]) hc (-x) U
  refine ⟨max a b, fun y hy t ht => ?_⟩
  have hp := (hy.segment hu t).upper hu hf hbf.le (left_mem_Icc.mpr ht) (hy.1.le.trans hb)
  have hn := (hy.neg.segment hu.neg t).upper hu.neg hrf haf.le (left_mem_Icc.mpr ht)
    (hy.neg.1.le.trans ha)
  exact abs_le.mpr ⟨neg_le.mp (hn.trans (le_max_left _ _)), hp.trans (le_max_right _ _)⟩

def IntegerEquilibriaBounded (f : ℝ → ℝ) :=
  ∀ n : ℤ, ∃ R : ℝ, ∀ x : ℝ, f x + n = 0 → |x| ≤ R

private theorem speed_of_integer_equilibria (he : Estimate f K c) (hf : LocallyLipschitz f)
    (h0 : f 0 = 0) (hc : 0 < c) (hb : IntegerEquilibriaBounded f) (n : ℕ) :
    ∃ R : ℕ, ∀ x : ℝ, (R:ℝ) ≤ x → (n:ℝ) ≤ |f x| := by
  obtain ⟨A,hA⟩ := hb n
  obtain ⟨R,hR⟩ := exists_nat_gt A
  refine ⟨R,fun x hx => ?_⟩
  by_contra! h
  obtain ⟨b,hb',hbf⟩ := he.unbounded_speed hf h0 hc x n
  have hxn : -(n:ℝ) ≤ f x := by linarith [(abs_lt.mp h).1]
  have hbn : f b ≤ -(n:ℝ) := by linarith
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc' hb' hf.continuous.continuousOn
    (show -(n:ℝ) ∈ _ from ⟨hbn,hxn⟩)
  exact hR.not_ge (hx.trans (hz.1.trans ((le_abs_self z).trans
    (hA z (by rw [hfz, Int.cast_natCast]; ring)))))

theorem GES.iss_iff_integer_equilibria (he : GES f) (hf : LocallyLipschitz f)
    (h0 : f 0 = 0) : ISS f ↔ IntegerEquilibriaBounded f := by
  constructor
  · rintro ⟨γ,hg⟩ n
    refine ⟨γ |(n:ℝ)|, fun x hx => ?_⟩
    simpa [show f x = -(n:ℝ) by linarith] using hg.hold x
  · intro hb
    obtain ⟨K,c,_,hc,he⟩ := he
    have hbr : IntegerEquilibriaBounded (reflectField f) := by
      intro n
      obtain ⟨R,hR⟩ := hb (-n)
      refine ⟨R, fun x hx => ?_⟩
      unfold reflectField at hx
      simpa only [abs_neg] using hR (-x) (by rw [Int.cast_neg]; linarith)
    refine (iss_iff hf h0).mpr ⟨he.inward hf h0 hc, fun n => ?_⟩
    obtain ⟨R,hR⟩ := speed_of_integer_equilibria he hf h0 hc hb n
    obtain ⟨S,hS⟩ := speed_of_integer_equilibria he.reflect (locallyLipschitz_reflectField hf)
      (by simp [reflectField,h0]) hc hbr n
    refine ⟨max R S, fun x hx => ?_⟩
    rw [Nat.cast_max, max_le_iff] at hx
    rcases le_total 0 x with hp|hn
    · exact hR x (by simpa only [abs_of_nonneg hp] using hx.1)
    · simpa [reflectField] using hS (-x) (by simpa only [abs_of_nonpos hn] using hx.2)


/-- Allowing a bounded gain of class K gives the same existence question.
The new gain adds the identity and retains the original transient. -/
theorem iss_iff_classK :
    ISS f ↔ ∃ γ : ℝ → ℝ, γ 0 = 0 ∧ ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧
      ∃ β, KL β ∧ ForcedEstimate f β γ := by
  constructor
  · rintro ⟨γ,hg,he⟩
    exact ⟨γ,hg.1,hg.2.1,hg.2.2.1,he⟩
  · rintro ⟨γ,h0,hc,hm,β,hβ,he⟩
    refine ⟨fun U => γ U + U, ⟨by simp [h0],hc.add continuousOn_id,
      fun _ hx _ hy hxy => add_lt_add (hm hx hy hxy) hxy,?_⟩,β,hβ,?_⟩
    · apply tendsto_atTop.2
      intro r
      filter_upwards [eventually_ge_atTop (max 0 r)] with s hs
      obtain ⟨hs0,hsr⟩ := max_le_iff.mp hs
      have hgs : 0 ≤ γ s := h0.ge.trans (hm.monotoneOn (mem_Ici.mpr le_rfl) hs0 hs0)
      exact hsr.trans (le_add_of_nonneg_left hgs)
    · intro u U hu x
      obtain ⟨hex,h⟩ := he _ _ hu x
      exact ⟨hex,fun y hy t ht => (h _ hy _ ht).trans
        (add_le_add le_rfl (le_add_of_nonneg_right hu.1))⟩

/-- Under GES every L∞ input has a global, bounded Carathéodory solution.
All solutions from the same initial state share the bound. -/
theorem GES.bounded_trajectories (he : GES f) (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hu : MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Ici 0))) (x : ℝ) :
    (∃ y, Caratheodory f u x y) ∧
    ∃ R : ℝ, ∀ y, Caratheodory f u x y → ∀ t : ℝ, 0 ≤ t → |y t| ≤ R := by
  have hb := bound_inputNorm hu
  obtain ⟨R,hR⟩ := he.bounded_input hf h0 hb x
  obtain ⟨_,_,_,hc,h⟩ := he
  obtain ⟨y,hy⟩ := exists_forced hf h0 (h.inward hf h0 hc) hb x
  exact ⟨⟨y,(forced_iff_caratheodory hf.continuous hb).mp hy⟩,
    R,fun _ hz => hR _ ((forced_iff_caratheodory hf.continuous hb).mpr hz)⟩

end Rates
