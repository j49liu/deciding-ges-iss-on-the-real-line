import Rates.ForwardLower
import Rates.ForwardUpper
import Rates.Universal

/-! Section 4. The Π₂-completeness of forward completeness on the real line. -/

namespace Rates

def OutwardPromises (f : ℝ → ℝ) : Prop :=
  Function.Odd f ∧ HasDerivAt f 1 0 ∧ ∀ x, x ≠ 0 → 0 < x * f x

/-- A single fixed family witnesses hardness for all Π₂ predicates. -/
theorem forward_complete : Complete Scalar.PiTwo OutwardPromises ForwardComplete := by
  constructor
  · obtain ⟨p,hp,h⟩ := upper_forward
    exact ⟨p,hp,fun a ha => h a ha.1.spec.1 ha.lip⟩
  obtain ⟨F,hF,h⟩ := Forward.family Universal.enumerable
  refine ⟨F,hF,?_,?_⟩
  · intro e
    obtain ⟨h₀,ho,hd,hs,_⟩ := h e
    exact ⟨h₀,ho,hd,hs⟩
  · intro p hp
    obtain ⟨W,hW,hw⟩ := Scalar.finite_sections hp
    obtain ⟨u,hu,he⟩ := Universal.universal hW
    refine ⟨u,hu.to_comp,fun e => ?_⟩
    have hiff : p e ↔ Set.Infinite {n | W e n} := by
      simpa only [not_not,Set.Infinite] using not_congr (hw e)
    rw [show W e = Universal.U (u e) from funext fun i => propext (he e i)] at hiff
    exact hiff.trans (h _).2.2.2.2

end Rates
