import Rates.Universal
import Rates.Hierarchy

/-! Diagonal proofs of strictness at levels two and three. These statements
also apply to decision procedures required to halt only on promised inputs. -/

namespace Rates
open Scalar
namespace Separation
variable {p : ℕ → Prop}

private theorem code {R : ℕ → ℕ → Prop} (h : Enumerable R) :
    ∃ i, ∀ x n, R x n ↔ Universal.U (Nat.pair i x) n := by
  unfold Enumerable REPred Partrec at h
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨Encodable.encode c,?_⟩
  intro x n
  change R x n ↔ Universal.U (Machine.encodeInstance c x) n
  simp only [Universal.U,Machine.program_encodeInstance,Machine.data_encodeInstance]
  change R x n ↔ (Machine.partialEval (Machine.encodeInstance c (Encodable.encode (x,n)))).Dom
  simp only [Machine.partialEval,Machine.program_encodeInstance,Machine.data_encodeInstance,hc,
    Encodable.encodek,Part.coe_some,Part.bind_some]
  change R x n ↔ ∃ _ : R x n, True
  simp

private theorem all_iff {R : ℕ → ℕ → Prop} (h : Enumerable R) :
    PiTwo (fun e => ∀ n, R e n) := ⟨R,h,fun _ => not_forall⟩

private theorem rel_pre {R : ℕ → ℕ → Prop} (h : Enumerable R)
    {g : ℕ → ℕ} (hg : Primrec g) : Enumerable (fun x => R (g x)) :=
  Partrec.comp (show REPred _ from h) ((hg.comp Primrec.fst).pair Primrec.snd).to_comp

theorem piTwo_separation : ∃ p : ℕ → Prop, PiTwo p ∧ ¬ SigmaTwo p := by
  let R := fun x n => Universal.U (Nat.pair x x) n
  have h : Enumerable R :=
    rel_pre Universal.enumerable (g := fun x => Nat.pair x x) (Primrec₂.natPair.comp .id .id)
  refine ⟨_,all_iff h,?_⟩
  rintro ⟨V,hV,he⟩
  obtain ⟨i,hi⟩ := code hV
  apply iff_not_self (a := ∀ n, R i n)
  simpa only [R,hi,not_forall] using he i

theorem piThree_separation : ∃ p : ℕ → Prop, PiThree p ∧ ¬ SigmaThree p := by
  let R := fun z n => Universal.U (Nat.pair z.unpair.1 z) n
  have h : Enumerable R :=
    rel_pre Universal.enumerable (g := fun z => Nat.pair z.unpair.1 z)
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair) .id)
  let p := fun e => ¬∃ i, ∀ n, R (Nat.pair e i) n
  have hp : PiThree p := ⟨_,all_iff h,fun e => not_not⟩
  refine ⟨p,hp,?_⟩
  rintro ⟨V,⟨W,hW,hv⟩,he⟩
  obtain ⟨i,hi⟩ := code hW
  have hh (z : ℕ) : V z ↔ ∀ n, Universal.U (Nat.pair i z) n := by
    simpa only [hi,not_not,not_exists] using not_congr (hv z)
  apply not_iff_self (a := ∃ j, ∀ n, Universal.U (Nat.pair i (Nat.pair i j)) n)
  simpa only [p,R,Nat.unpair_pair,hh] using he i

theorem re_sigmaTwo (hp : REPred p) : SigmaTwo p := by
  obtain ⟨b,hb,h⟩ := bounded_matrix hp
  let R (e n : ℕ) := ¬Machine.BoundedTrace (b e) n
  have hR : PrimrecRel R := (Machine.boundedTrace_primrecRel.comp (hb.comp .fst) .snd).not
  refine ⟨R,(PrimrecPred.computablePred hR).to_re,fun e => ?_⟩
  simp only [R,not_not,h,Machine.predicate_iff_exists_bound]

theorem sigmaTwo_sigmaThree (hp : SigmaTwo p) : SigmaThree p := by
  obtain ⟨R,hR,he⟩ := hp
  have h : REPred (fun x : ℕ => R x.unpair.1 x.unpair.2) :=
    Partrec.comp (show REPred _ from hR) Computable.unpair
  have h' : PiTwo (fun x : ℕ => ¬ R x.unpair.1 x.unpair.2) := by
    simpa only [PiTwo,not_not] using re_sigmaTwo h
  exact ⟨_,h',fun e => by simp only [he,Nat.unpair_pair]⟩

theorem piTwo_sigmaThree (hp : PiTwo p) : SigmaThree p := by
  obtain ⟨R,hR,he⟩ := hp
  have h : Enumerable (fun z n => R z.unpair.1 n) :=
    Partrec.comp (show REPred _ from hR) ((Computable.fst.comp
      (Computable.unpair.comp Computable.fst)).pair Computable.snd)
  have h' : PiTwo (fun z : ℕ => p z.unpair.1) := ⟨_,h,fun z => he z.unpair.1⟩
  exact ⟨_,h',fun e => by simp⟩

theorem piTwo_piThree (hp : PiTwo p) : PiThree p := sigmaTwo_sigmaThree hp

theorem outside_two : ∃ p : ℕ → Prop, PiThree p ∧ ¬ SigmaTwo p := by
  obtain ⟨p,hp,hn⟩ := piThree_separation
  exact ⟨p,hp,fun h => hn (sigmaTwo_sigmaThree h)⟩

theorem sigmaThree_separation : ∃ p : ℕ → Prop, SigmaThree p ∧ ¬ PiThree p := by
  obtain ⟨p,hp,hn⟩ := piThree_separation
  exact ⟨_,hp,fun h => hn (by simpa only [PiThree,not_not] using h)⟩

theorem sigmaTwo_separation : ∃ p : ℕ → Prop, SigmaTwo p ∧ ¬ PiTwo p := by
  obtain ⟨p,hp,hn⟩ := piTwo_separation
  exact ⟨_,hp,fun h => hn (by simpa only [PiTwo,not_not] using h)⟩

theorem sigmaTwo_comp {q : ℕ → Prop} (hq : SigmaTwo q) {u : ℕ → ℕ}
    (hu : Computable u) (h : ∀ e, p e ↔ q (u e)) : SigmaTwo p := by
  obtain ⟨R,hR,he⟩ := hq
  exact ⟨fun e n => R (u e) n, Partrec.comp (show REPred _ from hR)
    ((hu.comp .fst).pair .snd),fun e => (h e).trans (he _)⟩

end Separation

/-- Even on the hardness promise, no Σ₂ index set can decide a Π₃-hard
property. -/
theorem Hard.no_sigmaTwo {D P} (h : Hard PiThree D P) :
    ¬∃ q, SigmaTwo q ∧ ∀ a : Expr, Domain a → D a.eval → (q a.code ↔ P a.eval) := by
  obtain ⟨p,hp,hn⟩ := Separation.outside_two
  obtain ⟨a,ha,he⟩ := h p hp
  rintro ⟨q,hq,h⟩
  exact hn (Separation.sigmaTwo_comp hq ha (fun e =>
    (he e).2.2.trans (h _ (he e).1 (he e).2.1).symm))

def HasUndecidable (C : Class) := ∃ p : ℕ → Prop, C p ∧ ¬ ComputablePred p

theorem HasUndecidable.piOne : HasUndecidable PiOne := by
  let p := fun e => ¬Machine.Predicate e
  have h : PiOne p := by simpa only [PiOne,p,not_not] using Machine.predicate_re
  exact ⟨p,h,fun hc => Machine.predicate_not_computable (by simpa [p] using hc.not)⟩

theorem HasUndecidable.sigmaTwo : HasUndecidable SigmaTwo :=
  ⟨_,Separation.re_sigmaTwo Machine.predicate_re,Machine.predicate_not_computable⟩

theorem HasUndecidable.piTwo : HasUndecidable PiTwo := by
  obtain ⟨p,hp,hn⟩ := Separation.piTwo_separation
  exact ⟨_,hp,fun h => hn (Separation.re_sigmaTwo h.to_re)⟩

theorem HasUndecidable.piThree : HasUndecidable PiThree := by
  obtain ⟨p,hp,hn⟩ := Separation.outside_two
  exact ⟨_,hp,fun h => hn (Separation.re_sigmaTwo h.to_re)⟩

theorem HasUndecidable.sigmaThree : HasUndecidable SigmaThree :=
  ⟨_,Separation.sigmaTwo_sigmaThree (Separation.re_sigmaTwo Machine.predicate_re),
    Machine.predicate_not_computable⟩

theorem Hard.no_decider {C D P} (h : Hard C D P) (hc : HasUndecidable C) :
    ¬ Scalar.Solves (fun a => Domain a ∧ D a.eval) (fun a => P a.eval) := by
  obtain ⟨p,hp,hn⟩ := hc
  obtain ⟨a,ha,he⟩ := h p hp
  rintro ⟨c,hc⟩
  choose b hb using fun e => hc (a e) ⟨(he e).1,(he e).2.1⟩
  have hcomp : Computable b := (Nat.Partrec.Code.eval_part.comp (Computable.const c) ha).of_eq_tot
    (fun e => (hb e).1)
  apply hn
  have heq : ComputablePred (fun n : ℕ => n = 1) :=
    (Primrec.eq.comp .id (.const 1)).computablePred
  exact ComputablePred.computable_of_manyOneReducible
    ⟨b,hcomp,fun e => (he e).2.2.trans (hb e).2.symm⟩ heq

end Rates
