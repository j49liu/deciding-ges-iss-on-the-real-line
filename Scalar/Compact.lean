import Scalar.CompactCompiler

/-!
# Compact tests from implicit zero tests

Uniform semidecision of vanishing at a simple real zero of another formula
suffices. A derivative of the formula under test serves as the defining
equation. When the formula vanishes identically, the equation x = 0 suffices.
-/

namespace Scalar

open Expr.Compiler

def SimpleImplicitZeros : Prop :=
  ∃ check : ℕ × ℕ → Prop, REPred check ∧
    ∀ F G : Expr, F.Everywhere → G.Everywhere →
      (check (F.code,G.code) ↔ ∃ x, G.eval x = 0 ∧ deriv G.eval x ≠ 0 ∧ F.eval x = 0)

/-- Enumeration across the differentiated equations also finds zeros of even order. -/
theorem SimpleImplicitZeros.realZeros (h : SimpleImplicitZeros) :
    ∃ Z : ℕ → Prop, REPred Z ∧ ∀ a : Expr, a.Everywhere →
      (Z a.code ↔ ∃ x, a.eval x = 0) := by
  obtain ⟨R,hR,hE⟩ := h
  refine ⟨fun n => ∃ k, R (n, definingCode n k), ?_, ?_⟩
  · apply project_enumerable
    exact Partrec.comp hR (Primrec.fst.pair (definingCode_pr.comp .fst .snd)).to_comp
  · intro a ha
    simp only [definingCode_spec, hE _ _ ha (ha.defining _)]
    constructor
    · rintro ⟨k,x,_,_,hx⟩
      exact ⟨x,hx⟩
    · rintro ⟨x,hx⟩
      exact ha.exists_simple hx

/-- The composition works on finite expression codes. -/
theorem SimpleImplicitZeros.compactFailures (h : SimpleImplicitZeros) : CompactFailures := by
  obtain ⟨Z,hZ,hiff⟩ := h.realZeros
  let r := fun x : CompactQuery => (Window.compile x).bind fun n =>
    Part.assert (Z n) (fun _ => Part.some ())
  have hr : Partrec r := Window.compile_partrec.bind ((Partrec.comp hZ Computable.snd).to₂)
  refine ⟨_, hr.dom_re, fun a ha k d m u v => ?_⟩
  have he := Window.encoded a ha k d m u v
  simp only [r, Window.compile_code, Part.bind_some]
  simp only [Part.assert, Part.some, exists_const_iff, and_true, nonempty_prop, hiff _ he.1]
  exact he.2

end Scalar
