import Rates.UpperInward
import Rates.UpperArith

/-! Arithmetic upper bounds for the phase-line criteria for ISS and
existence of a computable gain. The sector criterion is in UpperTail. -/

namespace Rates
open Upper

theorem upper_iss : ∃ p, PiThree p ∧ ∀ a : Scalar.Expr, a.Everywhere → Continuous a.eval →
    (p a.code ↔ Inward a.eval ∧ ProperForce a.eval) := by
  obtain ⟨p,hp,h⟩ := tail_counter
  obtain ⟨c⟩ := has_compact
  refine ⟨_,arbitrary (intervals_re c) hp,fun a ha hc => ?_⟩
  simp only [h a ha hc, inward_iff c a ha, ProperForce]

theorem upper_gain : ∃ p, SigmaThree p ∧ ∀ a : Scalar.Expr, a.Everywhere → Continuous a.eval →
    (p a.code ↔ Inward a.eval ∧ ∃ B, Computable B ∧ Tail a.eval B) := by
  obtain ⟨p,hp,h⟩ := tail_counter
  obtain ⟨c⟩ := has_compact
  refine ⟨_,computed (intervals_re c) hp,fun a ha hc => ?_⟩
  simp only [h a ha hc, inward_iff c a ha, Tail]

end Rates
