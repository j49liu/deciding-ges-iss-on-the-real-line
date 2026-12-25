import Rates.ClassifyForcing
import Rates.FastSyntaxCodes
import Rates.FastGrowth

/-! # ISS and the existence of a linear gain for entire fields of at most linear growth -/

noncomputable section
namespace Rates
open Scalar

def ExpUpperBound (C : Class) (P : Property) :=
  ∃ p, C p ∧ ∀ a : Expr, ExpDomain a → (p a.code ↔ P a.eval)

def ExpHard (C : Class) (D P : Property) :=
  ∀ p, C p → ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
    ∀ e, ExpDomain (a e) ∧ D (a e).eval ∧ (p e ↔ P (a e).eval)

def ExpFixedHard (C : Class) (D P : Property) :=
  ∃ F, Exponential F ∧ (∀ e, F e 0 = 0 ∧ D (F e)) ∧
    ∀ p, C p → ∃ u : ℕ → ℕ, Computable u ∧ ∀ e, p e ↔ P (F (u e))

theorem ExpFixedHard.hard {C D P} (h : ExpFixedHard C D P) : ExpHard C D P := by
  obtain ⟨F,hf,hd,hr⟩ := h
  obtain ⟨a,ha,ha'⟩ := hf.codes
  intro p hp
  obtain ⟨u,hu,h⟩ := hr _ hp
  refine ⟨fun e => a (u e),ha.to_comp.comp hu,fun e => ?_⟩
  exact ⟨⟨(ha' _).1,by rw [(ha' _).2,(hd _).1]⟩,by rw [(ha' _).2]; exact (hd _).2,
    by rw [(ha' _).2]; exact h e⟩

structure ExpComplete (C : Class) (D P : Property) : Prop where
  upper : ExpUpperBound C P
  lower : ExpFixedHard C D P

def Growth (f : ℝ → ℝ) : Prop := ∀ x, |f x| ≤ |x|

theorem GrowthFamily.nominal {g : ℕ → ℝ → ℝ} {K : ℝ} (h : GrowthFamily g K) (e : ℕ) :
    Nominal K (g e) := ⟨⟨h.odd e, h.slope e, h.inward e⟩, h.estimate e⟩

theorem Exponential.locLip {g : ℕ → ℝ → ℝ} (h : Exponential g) (e : ℕ) :
    LocallyLipschitz (g e) := (h.analytic e).contDiff.locallyLipschitz

theorem growth_iss_upper : ExpUpperBound PiThree ISS := by
  obtain ⟨p,hp,h⟩ := upper_iss
  exact ⟨p,hp,fun a ha => (h a ha.1.spec.1 ha.lip.continuous).trans
    (iss_iff ha.lip ha.2).symm⟩

theorem growth_linear_upper : ExpUpperBound SigmaTwo LinearGain := by
  obtain ⟨p,hp,h⟩ := upper_linear
  exact ⟨p,hp,fun a ha => (h a ha.1.spec.1 ha.lip.continuous).trans
    (linear_iff_sector ha.lip ha.2).symm⟩

theorem growth_iss_complete {K : ℝ} (hK : 1 < K) :
    ExpComplete PiThree (fun f => Nominal K f ∧ Growth f) ISS := by
  obtain ⟨Q,N,h⟩ := encode_relation Universal.w_enumerable
  obtain ⟨g,hg,hw⟩ := h.growth_column hK
  exact ⟨growth_iss_upper, g, hg.exponential, fun e => ⟨hg.zero e, hg.nominal e, hg.growth e⟩,
    iss_reduction hw hg.exponential.locLip hg.zero hg.inward⟩

theorem growth_linear_complete {K : ℝ} (hK : 1 < K) :
    ExpComplete SigmaTwo (fun f => Quadratic K 4 16 f ∧ Growth f) LinearGain := by
  obtain ⟨Q,N,h⟩ := encode_relation Universal.w_enumerable
  obtain ⟨g,hg,ht,hs,-⟩ := h.growth_linear hK
  exact ⟨growth_linear_upper, g, hg.exponential, fun e => ⟨hg.zero e,
    quadratic_of_threshold hK.le (by norm_num) (by norm_num)
      (hg.exponential.locLip e) (hg.zero e) (hg.nominal e) (ht e), hg.growth e⟩,
    linear_reduction hs hg.exponential.locLip hg.zero⟩

end Rates
