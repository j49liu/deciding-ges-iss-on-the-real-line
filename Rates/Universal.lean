import Rates.Language
import Scalar.Hierarchy
namespace Rates.Universal
open Scalar Encodable Machine Nat.Partrec.Code
/-- A section contains exactly the labels accepted by the program on the paired data. -/
def U (e n : ℕ) : Prop := Predicate (encodeInstance (program e) (encode (data e,n)))

theorem enumerable : Enumerable U := by
  have h : Primrec (fun a : ℕ × ℕ =>
      encodeInstance (program a.1) (encode (data a.1,a.2))) :=
    encodeInstance_primrec₂.comp (program_primrec.comp .fst)
      (Primrec.encode.comp ((data_primrec.comp .fst).pair .snd))
  exact Partrec.comp predicate_re h.to_comp

/-- The change of parameter embeds every section unchanged. -/
theorem universal {R : ℕ → ℕ → Prop} (h : Enumerable R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e n, R e n ↔ U (f e) n := by
  unfold Enumerable REPred Partrec at h
  obtain ⟨c,hc⟩ := exists_code.mp h
  refine ⟨encodeInstance c,encodeInstance_primrec₂.comp (.const c) .id,?_⟩
  intro e n
  simp only [U,program_encodeInstance,data_encodeInstance]
  change R e n ↔ (partialEval (encodeInstance c (encode (e,n)))).Dom
  rw [show partialEval (encodeInstance c (encode (e,n))) =
      Part.bind (decode (α := ℕ × ℕ) (encode (e,n)))
        (fun a : ℕ × ℕ => (Part.assert (R a.1 a.2) fun _ => Part.some ()).map encode) by
    simp only [partialEval,program_encodeInstance,data_encodeInstance]
    rw [hc]]
  simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
  change R e n ↔ ∃ _ : R e n, True
  simp

end Rates.Universal
