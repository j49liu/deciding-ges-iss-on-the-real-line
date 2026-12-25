import Rates.UpperTail

/-! Quantifier normal forms for strict compact tests with either arbitrary
or program-computed tail cutoffs. -/

namespace Rates.Upper
open Scalar Scalar.Tail.Search

variable {I : ℕ → ℕ → Prop} {p : Triple → Prop}

/-- The compact test and the tail cutoff for a fixed level can be coded
together by a pair of natural numbers. -/
private theorem cutoff (hi : Scalar.Enumerable I) (hp : REPred p) :
    Scalar.SigmaTwo (fun x : ℕ => I x.unpair.1 x.unpair.2 ∧
      ∃ R, ¬p (x.unpair.1,x.unpair.2,R)) := by
  obtain ⟨b,hb,h⟩ := bounded_matrix hp
  obtain ⟨a,ha,h'⟩ := bounded_matrix (p := fun y : ℕ × ℕ => I y.1 y.2) hi
  let P (x k t : ℕ) :=
    Machine.BoundedTrace (a x.unpair) k.unpair.1 ∧
    ¬Machine.BoundedTrace (b (x.unpair.1,x.unpair.2,k.unpair.2)) t
  have hx : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp .fst)
  have hk : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp .fst)
  have hP : PrimrecPred fun z : (ℕ × ℕ) × ℕ => P z.1.1 z.1.2 z.2 :=
    (Machine.boundedTrace_primrecRel.comp (ha.comp hx) (Primrec.fst.comp hk)).and
      (Machine.boundedTrace_primrecRel.comp (hb.comp ((Primrec.fst.comp hx).pair
        ((Primrec.snd.comp hx).pair (Primrec.snd.comp hk)))) .snd).not
  have he : (fun x : ℕ => I x.unpair.1 x.unpair.2 ∧ ∃ R, ¬p (x.unpair.1,x.unpair.2,R)) =
      fun x => ∃ k, ∀ t, P x k t := by
    ext x
    rw [h' x.unpair, Machine.predicate_iff_exists_bound]
    constructor
    · rintro ⟨⟨u,hu⟩,R,hR⟩
      refine ⟨Nat.pair u R,fun t => ?_⟩
      simp only [P,Nat.unpair_pair]
      exact ⟨hu,fun ht => hR ((h _).mpr (Machine.boundedTrace_sound ht))⟩
    · rintro ⟨k,hk⟩
      refine ⟨⟨_,(hk 0).1⟩,k.unpair.2,fun hR => ?_⟩
      obtain ⟨t,ht⟩ := (Machine.predicate_iff_exists_bound _).mp ((h _).mp hR)
      exact (hk t).2 ht
  rw [he]
  exact sigmaTwo_of_matrix (P := P) hP.computablePred

theorem arbitrary (hi : Scalar.Enumerable I) (hp : REPred p) :
    PiThree fun e => (∀ M, I e M) ∧ ∀ M, ∃ R, ¬p (e,M,R) := by
  let C := fun x : ℕ => I x.unpair.1 x.unpair.2 ∧ ∃ R, ¬p (x.unpair.1,x.unpair.2,R)
  have hc : Scalar.PiTwo (fun x => ¬C x) := by simpa [PiTwo,C] using cutoff hi hp
  refine ⟨_,hc,?_⟩
  intro e
  simp only [C,Nat.unpair_pair,← not_forall,forall_and]

open Nat.Partrec.Code Denumerable Encodable
def run (i M : ℕ) : Part ℕ := (ofNat Nat.Partrec.Code i).eval M

/-- One index is used both for testing compact intervals and for checking a
bounded trace of a putative counterexample. -/
private def check (b : Triple → ℕ) (u n : ℕ) : Prop :=
  let M := n.unpair.1
  let R := n.unpair.2.unpair.1
  let t := n.unpair.2.unpair.2.unpair.1
  let s := n.unpair.2.unpair.2.unpair.2
  ¬ (evaln t (ofNat Nat.Partrec.Code u.unpair.2) M = some R ∧
     Machine.BoundedTrace (b (u.unpair.1,M,R)) s)

private theorem check_pr {b : Triple → ℕ} (hb : Primrec b) : PrimrecRel (check b) := by
  have hu : Primrec fun z : ℕ × ℕ => z.1.unpair := Primrec.unpair.comp .fst
  have hn : Primrec fun z : ℕ × ℕ => z.2.unpair := Primrec.unpair.comp .snd
  have hm := Primrec.fst.comp hn
  have hr := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp hn))
  have hts := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp hn)))
  have hc := (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp hu)
  have he := primrec_evaln.comp (((Primrec.fst.comp hts).pair hc).pair hm)
  exact PrimrecPred.not ((Primrec.eq.comp he (Primrec.option_some.comp hr)).and
    (Machine.boundedTrace_primrecRel.comp (hb.comp
      ((Primrec.fst.comp hu).pair (hm.pair hr))) (Primrec.snd.comp hts)))

def sound (p : Triple → Prop) (u : ℕ) := ∀ M R, R ∈ run u.unpair.2 M → ¬p (u.unpair.1,M,R)

private theorem sound_iff {b : Triple → ℕ} (h : ∀ z, p z ↔ Machine.Predicate (b z)) (u : ℕ) :
    (∀ n, check b u n) ↔ sound p u := by
  constructor
  · intro hl M R hR hp
    obtain ⟨t,ht⟩ := evaln_complete.mp hR
    obtain ⟨s,hs⟩ := (Machine.predicate_iff_exists_bound _).mp ((h _).mp hp)
    have hh := hl (Nat.pair M (Nat.pair R (Nat.pair t s)))
    simp only [check,Nat.unpair_pair] at hh
    exact hh ⟨ht,hs⟩
  · intro hr n
    rintro ⟨h₁,h₂⟩
    exact hr _ _ (evaln_sound h₁) ((h _).mpr (Machine.boundedTrace_sound h₂))

def program (I : ℕ → ℕ → Prop) (p : Triple → Prop) (u : ℕ) :=
  (∀ M, I u.unpair.1 M) ∧ (∀ M, (run u.unpair.2 M).Dom) ∧ sound p u

theorem program_class (hi : Scalar.Enumerable I) (hp : REPred p) :
    Scalar.PiTwo (program I p) := by
  obtain ⟨b,hb,h⟩ := bounded_matrix hp
  have hf : Primrec fun z : ℕ × ℕ => (z.1.unpair.1,z.2) :=
    (Primrec.fst.comp (Primrec.unpair.comp .fst)).pair .snd
  have hg : Primrec fun z : ℕ × ℕ => Nat.pair z.1.unpair.2 z.2 :=
    Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.unpair.comp .fst)) .snd
  have hI := pre (show REPred (fun z : ℕ × ℕ => I z.1 z.2) from hi) hf
  have hD := pre Machine.predicate_re hg
  have hcheck : REPred (fun z : ℕ × ℕ => check b z.1 z.2) :=
    (PrimrecPred.computablePred (check_pr hb)).to_re
  refine ⟨fun u n => I u.unpair.1 n ∧ Machine.Predicate (Nat.pair u.unpair.2 n) ∧ check b u n,
    both hI (both hD hcheck),?_⟩
  intro u
  simp only [← not_forall,forall_and,sound_iff h,program,Machine.Predicate,Machine.partialEval,
    Machine.program,Machine.data,Nat.unpair_pair,run]

theorem computed (hi : Scalar.Enumerable I) (hp : REPred p) :
    SigmaThree fun e => (∀ M, I e M) ∧ ∃ B : ℕ → ℕ, Computable B ∧ ∀ M, ¬p (e,M,B M) := by
  refine ⟨_,program_class hi hp,?_⟩
  intro e
  simp only [program,sound,Nat.unpair_pair]
  constructor
  · rintro ⟨hI,B,hB,hb⟩
    obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hB.partrec)
    refine ⟨encode c,hI,?_,?_⟩
    · intro M; simp [run,hc]
    · intro M R hR
      simp [run,hc] at hR
      exact hR.symm ▸ hb M
  · rintro ⟨i,hI,hd,hs⟩
    let B := fun M => (run i M).get (hd M)
    have hB : ∀ M, B M ∈ run i M := fun M => ⟨hd M,rfl⟩
    have hr : Partrec (run i) := eval_part.comp (Computable.const _) Computable.id
    exact ⟨hI,B,hr.of_eq_tot hB,fun M => hs M _ (hB M)⟩

end Rates.Upper
