import Mathlib

/-!
# Natural inputs, bounded traces and the first success relation

The unary universal machine and its proofs are adapted from Jun Liu's HGAS
formalization, HGAS/Arithmetic/ExecutableMRDPBoundary.lean. We use only its
bounded simulator and universality argument.
-/

namespace Scalar
open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code
namespace Machine
/-- Decode the program component of a paired natural input. -/
def program (input : ℕ) : Code :=
  ofNat Code input.unpair.1

/-- Decode the data component of a paired natural input. -/
def data (input : ℕ) : ℕ :=
  input.unpair.2

/-- Canonically encode one universal-machine instance. -/
def encodeInstance (program : Code) (input : ℕ) : ℕ :=
  Nat.pair (encode program) input

@[simp]
theorem program_encodeInstance (source : Code) (input : ℕ) :
    program (encodeInstance source input) = source := by
  simp [program, encodeInstance]

@[simp]
theorem data_encodeInstance (source : Code) (input : ℕ) :
    data (encodeInstance source input) = input := by
  simp [data, encodeInstance]

/-- Instance encoding is primitive recursive in both arguments. -/
theorem encodeInstance_primrec₂ : Primrec₂ encodeInstance :=
  Primrec₂.natPair.comp₂
    (Primrec.encode.comp₂ Primrec₂.left) Primrec₂.right

/-- Universal partial evaluation on the paired input `(program,data)`. -/
def partialEval (input : ℕ) : Part ℕ :=
  eval (program input) (data input)

/-- The unary universal halting predicate on natural-number codes. -/
def Predicate (input : ℕ) : Prop :=
  (partialEval input).Dom

/-- The bounded evaluator is an executable finite computation trace
checker. -/
def boundedEval (input bound : ℕ) : Option ℕ :=
  evaln bound (program input) (data input)

/-- Boolean bounded-halting checker. -/
def boundedHalts (input bound : ℕ) : Bool :=
  (boundedEval input bound).isSome

/-- Propositional form of the finite trace checker. -/
def BoundedTrace (input bound : ℕ) : Prop :=
  boundedHalts input bound = true

instance boundedTraceDecidable (input bound : ℕ) :
    Decidable (BoundedTrace input bound) :=
  by
    unfold BoundedTrace
    infer_instance

theorem program_primrec : Primrec program := by
  exact (Primrec.ofNat Code).comp
    (Primrec.fst.comp Primrec.unpair)

theorem data_primrec : Primrec data :=
  Primrec.snd.comp Primrec.unpair

theorem boundedEval_primrec :
    Primrec fun pair : ℕ × ℕ => boundedEval pair.1 pair.2 := by
  exact primrec_evaln.comp
    ((Primrec.snd.pair (program_primrec.comp Primrec.fst)).pair
      (data_primrec.comp Primrec.fst))

theorem boundedHalts_primrec :
    Primrec fun pair : ℕ × ℕ => boundedHalts pair.1 pair.2 :=
  Primrec.option_isSome.comp boundedEval_primrec

theorem boundedHalts_primrec₂ : Primrec₂ boundedHalts :=
  boundedHalts_primrec

theorem boundedTrace_primrecRel : PrimrecRel BoundedTrace := by
  refine ⟨inferInstance, ?_⟩
  convert boundedHalts_primrec using 1
  funext a
  change decide (boundedHalts a.1 a.2 = true) = _
  cases boundedHalts a.1 a.2 <;> rfl

theorem boundedHalts_eq_true_iff (input bound : ℕ) :
    boundedHalts input bound = true ↔
      ∃ output, output ∈ boundedEval input bound := by
  simpa [boundedHalts, Option.mem_def] using
    (Option.isSome_iff_exists (x := boundedEval input bound))

/-- Increasing the resource bound preserves a successful finite trace. -/
theorem boundedTrace_mono {input smaller larger : ℕ}
    (hbound : smaller ≤ larger) :
    BoundedTrace input smaller → BoundedTrace input larger := by
  intro htrace
  obtain ⟨output, houtput⟩ :=
    (boundedHalts_eq_true_iff input smaller).1 htrace
  apply (boundedHalts_eq_true_iff input larger).2
  exact ⟨output, evaln_mono hbound houtput⟩

theorem predicate_iff_exists_bound (input : ℕ) :
    Predicate input ↔ ∃ bound, BoundedTrace input bound := by
  rw [Predicate, partialEval, Part.dom_iff_mem]
  constructor
  · rintro ⟨output, houtput⟩
    rw [evaln_complete] at houtput
    obtain ⟨bound, hbound⟩ := houtput
    exact ⟨bound, (boundedHalts_eq_true_iff input bound).2
      ⟨output, hbound⟩⟩
  · rintro ⟨bound, hbound⟩
    obtain ⟨output, houtput⟩ :=
      (boundedHalts_eq_true_iff input bound).1 hbound
    exact ⟨output, evaln_sound houtput⟩

/-- Every successful bounded trace is sound for unbounded evaluation. -/
theorem boundedTrace_sound {input bound : ℕ}
    (htrace : BoundedTrace input bound) :
    Predicate input :=
  (predicate_iff_exists_bound input).2 ⟨bound, htrace⟩

theorem partialEval_partrec : Partrec partialEval :=
  eval_part.comp program_primrec.to_comp data_primrec.to_comp

theorem predicate_re : REPred Predicate :=
  partialEval_partrec.dom_re

/-- Every recursively enumerable predicate many-one reduces to the unary
universal halting predicate. -/
theorem re_manyOneReducible_predicate {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : REPred p) :
    p ≤₀ Predicate := by
  unfold REPred Partrec at hp
  obtain ⟨code, hcode⟩ := exists_code.mp hp
  let reduction (a : α) : ℕ := encodeInstance code (encode a)
  refine ⟨reduction, ?_, ?_⟩
  · exact (encodeInstance_primrec₂.comp
      (Primrec.const code) Primrec.encode).to_comp
  · intro a
    change p a ↔ (partialEval (reduction a)).Dom
    rw [show partialEval (reduction a) =
        Part.bind (decode (α := α) (encode a))
          (fun a => (Part.assert (p a) fun _ => Part.some ()).map encode) by
      simp only [reduction, partialEval, program_encodeInstance,
        data_encodeInstance]
      rw [hcode]]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
    change p a ↔ ∃ _ : p a, True
    simp

/-- Standard natural-number formulation of recursive-enumerability
completeness. -/
theorem predicate_re_complete :
    REPred Predicate ∧
      ∀ {p : ℕ → Prop}, REPred p → p ≤₀ Predicate :=
  ⟨predicate_re, fun hp => re_manyOneReducible_predicate hp⟩

/-- The universal predicate is not computable. -/
theorem predicate_not_computable : ¬ComputablePred Predicate := by
  intro h
  have reduction :=
    re_manyOneReducible_predicate (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible reduction h)

def First (e n : ℕ) : Prop :=
  BoundedTrace e n ∧ ∀ k < n, ¬BoundedTrace e k

theorem first_primrec : PrimrecRel First := by
  have h : PrimrecRel (fun k e => ¬BoundedTrace e k) :=
    PrimrecPred.not boundedTrace_primrecRel.swap
  exact PrimrecPred.and boundedTrace_primrecRel h.forall_lt.swap

theorem first_unique {e n m : ℕ} (hn : First e n) (hm : First e m) : n = m := by
  exact le_antisymm (le_of_not_gt fun h => hn.2 _ h hm.1)
    (le_of_not_gt fun h => hm.2 _ h hn.1)

theorem first_finite (e : ℕ) : Set.Finite {n | First e n} :=
  Set.Subsingleton.finite fun _ hn _ hm => first_unique hn hm

theorem halts_iff_first (e : ℕ) : Predicate e ↔ ∃ n, First e n := by
  rw [predicate_iff_exists_bound]
  exact ⟨fun h => ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩,
    fun ⟨n, hn⟩ => ⟨n, hn.1⟩⟩

/-- Any computable upper bound on the first success, even one constrained only
when the program halts, would decide the halting problem. -/
theorem no_first_bound (b : ℕ → ℕ) (hb : Computable b)
    (h : ∀ e n, First e n → n ≤ b e) : False := by
  apply predicate_not_computable
  have hr : ComputablePred fun e => BoundedTrace e (b e) := by
    refine ⟨inferInstance, ?_⟩
    convert boundedHalts_primrec₂.to_comp.comp Computable.id hb using 1
    funext a
    change decide (boundedHalts a (b a) = true) = boundedHalts a (b a)
    cases boundedHalts a (b a) <;> rfl
  refine hr.of_eq fun e => ⟨boundedTrace_sound, fun he => ?_⟩
  obtain ⟨n, hn⟩ := (halts_iff_first e).mp he
  exact boundedTrace_mono (h e n hn) hn.1

end Machine

/-- The input to the arithmetic representation theorem uses two natural coordinates. -/
def Enumerable (U : ℕ → ℕ → Prop) : Prop :=
  REPred (fun p : ℕ × ℕ => U p.1 p.2)

theorem Enumerable.vector {U : ℕ → ℕ → Prop} (h : Enumerable U) :
    REPred fun a : Fin 2 → ℕ => U (a 0) (a 1) := by
  have h0 : Primrec (fun a : Fin 2 → ℕ => a 0) := Primrec.fin_app.comp Primrec.id (.const 0)
  have h1 : Primrec (fun a : Fin 2 → ℕ => a 1) := Primrec.fin_app.comp Primrec.id (.const 1)
  exact Partrec.comp (show REPred _ from h) (h0.pair h1).to_comp

theorem Machine.first_enumerable : Enumerable Machine.First :=
  (PrimrecPred.computablePred Machine.first_primrec).to_re

end Scalar
