import Rates.ClassifyRate
import Rates.ClassifyGains
import Rates.Separation

/-!
# Completeness of the four index sets

The parameter e selects a section of a fixed universal c.e. relation.
The predicates below are defined on every natural number. Their hardness
uses ordinary computable many-one reductions.
-/

namespace Rates

open Scalar

namespace Separation
variable {p q : ℕ → Prop} {u : ℕ → ℕ}

theorem piTwo_comp (hq : PiTwo q) (hu : Computable u) (h : ∀ e, p e ↔ q (u e)) :
    PiTwo p := sigmaTwo_comp (p := fun e => ¬p e) hq hu (fun e => not_congr (h e))

theorem sigmaThree_comp (hq : SigmaThree q) (hu : Computable u) (h : ∀ e, p e ↔ q (u e)) :
    SigmaThree p := by
  obtain ⟨R,hR,he⟩ := hq
  let v (z : ℕ) := Nat.pair (u z.unpair.1) z.unpair.2
  have hv : Computable v :=
    Primrec₂.natPair.to_comp.comp (hu.comp (Computable.fst.comp .unpair)) (Computable.snd.comp .unpair)
  refine ⟨fun z => R (v z), piTwo_comp hR hv (fun _ => Iff.rfl), fun e => ?_⟩
  simp only [h e,he,v,Nat.unpair_pair]

theorem piThree_comp (hq : PiThree q) (hu : Computable u) (h : ∀ e, p e ↔ q (u e)) :
    PiThree p := sigmaThree_comp (p := fun e => ¬p e) hq hu (fun e => not_congr (h e))

end Separation

namespace IndexSets
open Universal

def Complete (C : Class) (p : ℕ → Prop) :=
  C p ∧ ∀ q, C q → q ≤₀ p

def FiniteSection (e : ℕ) := Set.Finite {n | U e n}

def InfiniteSection (e : ℕ) := Set.Infinite {n | U e n}

def FiniteColumns (e : ℕ) := ∀ j, Set.Finite {n | W e j n}

def ComputableSection (e : ℕ) := ComputablePred (U e)

/-- A finite section has a bound above which no entry ever appears. -/
private theorem finite_upper {A : ℕ → ℕ → Prop} (hA : Enumerable A) :
    SigmaTwo (fun e => Set.Finite {n | A e n}) := by
  let R (z : ℕ × ℕ) (k : ℕ) := A z.1 (z.2+1+k)
  have hr : REPred (fun z : (ℕ × ℕ) × ℕ => R z.1 z.2) := by
    have hp : Primrec (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.1.2+1+z.2)) :=
      (Primrec.fst.comp .fst).pair
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) .snd)
    exact Partrec.comp (show REPred _ from hA) hp.to_comp
  refine ⟨fun e m => ∃ k, R (e,m) k, project_enumerable (P := R) hr, ?_⟩
  intro e
  constructor
  · intro hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    refine ⟨m,?_⟩
    rintro ⟨k,hk⟩
    have : m+1+k ≤ m := hm hk
    omega
  · rintro ⟨m,h⟩
    apply (Set.finite_Iic m).subset
    intro n hn
    by_contra he
    have hmn : m+1 ≤ n := Nat.lt_of_not_ge he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact h ⟨k,hn⟩

theorem finite_complete : Complete SigmaTwo FiniteSection := by
  refine ⟨finite_upper enumerable, ?_⟩
  intro p hp
  obtain ⟨A,hA,h⟩ := finite_sections hp
  obtain ⟨u,hu,he⟩ := universal hA
  refine ⟨u,hu.to_comp,fun e => ?_⟩
  simpa only [he,FiniteSection] using h e

theorem infinite_complete : Complete PiTwo InfiniteSection := by
  constructor
  · change SigmaTwo (fun e => ¬ ¬FiniteSection e)
    simpa only [not_not] using finite_complete.1
  intro p hp
  obtain ⟨u,hu,he⟩ := finite_complete.2 (fun e => ¬ p e) hp
  exact ⟨u,hu,fun e => by
    change p e ↔ ¬FiniteSection (u e)
    simpa only [not_not] using not_congr (he e)⟩

private theorem flatten {R : ℕ → ℕ → ℕ → Prop}
    (hr : REPred fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2) :
    Enumerable (fun x n => R x.unpair.1 x.unpair.2 n) :=
  Partrec.comp hr (((Computable.fst.comp .unpair).comp .fst).pair
    (((Computable.snd.comp .unpair).comp .fst).pair .snd))

theorem columns_complete : Complete PiThree FiniteColumns := by
  constructor
  · let A (x n : ℕ) := W x.unpair.1 x.unpair.2 n
    have hA : Enumerable A := flatten w_enumerable
    let P (x : ℕ) := Set.Finite {n | A x n}
    have hm : PiTwo (fun x => ¬ P x) := by
      simpa only [PiTwo,not_not] using (show SigmaTwo P from finite_upper hA)
    exact ⟨_,hm,fun e => by simp [FiniteColumns,P,A,not_forall]⟩
  · intro p hp
    obtain ⟨u,hu,hh⟩ := reduce_columns hp
    exact ⟨u,hu.to_comp,hh⟩

/-- For the upper bound, the degree construction gives a computably
indexed family admitting a computable gain precisely on the recursive
sections. Pull the general upper bound back along its code map. -/
theorem computable_complete : Complete SigmaThree ComputableSection := by
  constructor
  · obtain ⟨p,hp,he⟩ := (computable_gain_complete (show (1:ℝ) < 2 by norm_num)).upper
    obtain ⟨g,hg,_,hr⟩ := degree (show (1:ℝ) < 2 by norm_num) enumerable
    obtain ⟨a,ha,hh⟩ := hg.restricted.codes
    apply Separation.sigmaThree_comp hp ha.to_comp
    intro e
    have hd : Domain (a e) := ⟨(hh e).1,by rw [(hh e).2,hg.zero]⟩
    rw [he _ hd,(hh e).2,hr.iff_computable]
    rfl
  · intro p hp
    obtain ⟨A,hA,h⟩ := rec_sections hp
    obtain ⟨u,hu,he⟩ := universal hA
    refine ⟨u,hu.to_comp,fun e => ?_⟩
    rw [h,show A e = U (u e) from funext fun n => propext (he e n)]
    rfl

open Separation

theorem finite_not_piTwo : ¬PiTwo FiniteSection := by
  obtain ⟨p,hp,hn⟩ := sigmaTwo_separation
  obtain ⟨u,hu,he⟩ := finite_complete.2 p hp
  exact fun h => hn (piTwo_comp h hu he)

theorem infinite_not_sigmaTwo : ¬SigmaTwo InfiniteSection := finite_not_piTwo

theorem columns_not_sigmaThree : ¬SigmaThree FiniteColumns := by
  obtain ⟨p,hp,hn⟩ := piThree_separation
  obtain ⟨u,hu,he⟩ := columns_complete.2 p hp
  exact fun h => hn (sigmaThree_comp h hu he)

theorem computable_not_piThree : ¬PiThree ComputableSection := by
  obtain ⟨p,hp,hn⟩ := sigmaThree_separation
  obtain ⟨u,hu,he⟩ := computable_complete.2 p hp
  exact fun h => hn (piThree_comp h hu he)

/-- Neither answer to the finiteness problem is c.e. -/
theorem finite_not_ce : ¬REPred FiniteSection ∧ ¬REPred InfiniteSection := by
  constructor
  · intro h
    apply finite_not_piTwo
    exact ⟨fun e _ => FiniteSection e, Partrec.comp h Computable.fst, fun _ => by simp⟩
  · exact fun h => infinite_not_sigmaTwo (re_sigmaTwo h)

theorem no_reduction_to_finite : ¬FiniteColumns ≤₀ FiniteSection := by
  rintro ⟨u,hu,he⟩
  exact columns_not_sigmaThree (sigmaTwo_sigmaThree (sigmaTwo_comp finite_complete.1 hu he))

theorem incomparable :
    (¬FiniteColumns ≤₀ ComputableSection) ∧ (¬ComputableSection ≤₀ FiniteColumns) := by
  constructor
  · rintro ⟨u,hu,he⟩
    exact columns_not_sigmaThree (sigmaThree_comp computable_complete.1 hu he)
  · rintro ⟨u,hu,he⟩
    exact computable_not_piThree (piThree_comp columns_complete.1 hu he)

end IndexSets

open IndexSets Separation

/-- Acceptance need only agree with P on valid inputs satisfying D. -/
def SemidecidesOn (D P : Property) :=
  ∃ q, REPred q ∧ ∀ a : Expr, Domain a → D a.eval → (q a.code ↔ P a.eval)

def NeitherAnswerCE (D P : Property) :=
  (¬SemidecidesOn D P) ∧ (¬SemidecidesOn D (fun f => ¬P f))

theorem Hard.neither_ce {C D P} (h : Hard C D P) (hp : C FiniteSection) :
    NeitherAnswerCE D P := by
  obtain ⟨a,ha,he⟩ := h FiniteSection hp
  constructor
  · rintro ⟨q,hq,h⟩
    have hc : REPred (fun e => q (a e).code) := Partrec.comp hq ha
    exact finite_not_ce.1 (hc.of_eq fun e =>
      (h _ (he e).1 (he e).2.1).trans (he e).2.2.symm)
  · rintro ⟨q,hq,h⟩
    have hc : REPred (fun e => q (a e).code) := Partrec.comp hq ha
    exact finite_not_ce.2 (hc.of_eq fun e =>
      (h _ (he e).1 (he e).2.1).trans (not_congr (he e).2.2.symm))

theorem verification_ce (K : Numeric.QCode) (hk : 1 ≤ Numeric.val K) :
    let D := fun f => Promises f ∧ RateOne f ∧ LinearGain f
    (¬SemidecidesOn D (fun f => Estimate f (Numeric.val K) 1)) ∧
      SemidecidesOn D (fun f => ¬ Estimate f (Numeric.val K) 1) := by
  obtain ⟨⟨p,hp,he⟩,hl⟩ := verify_complete K hk
  refine ⟨?_, fun n => ¬p n,hp,fun a ha _ => not_congr (he a ha)⟩
  rintro ⟨q,hq,h⟩
  have hn : PiOne (fun n => ¬Machine.Predicate n) := by
    simpa only [PiOne,not_not] using Machine.predicate_re
  obtain ⟨a,ha,h'⟩ := hl.hard _ hn
  have hc : REPred (fun e => q (a e).code) := Partrec.comp hq ha
  apply Machine.predicate_not_computable
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨Machine.predicate_re,
    hc.of_eq fun e => (h _ (h' e).1 (h' e).2.1).trans (h' e).2.2.symm⟩

theorem ges_neither_ce : NeitherAnswerCE Promises GES :=
  ges_complete.lower.hard.neither_ce finite_complete.1

theorem iss_neither_ce {K : ℝ} (hk : 1 < K) : NeitherAnswerCE (Nominal K) ISS := by
  have hp : PiTwo (fun e => ¬ FiniteSection e) := infinite_complete.1
  exact (iss_complete hk).lower.hard.neither_ce (piTwo_sigmaThree hp)

theorem linear_neither_ce {K : ℝ} (hk : 1 < K) :
    NeitherAnswerCE (Quadratic K 2 4) LinearGain :=
  (linear_complete hk).lower.hard.neither_ce finite_complete.1

theorem computable_gain_neither_ce {K : ℝ} (hk : 1 < K) :
    NeitherAnswerCE (fun f => Nominal K f ∧ ISS f) ComputableGain :=
  (computable_gain_complete hk).lower.hard.neither_ce (sigmaTwo_sigmaThree finite_complete.1)

/-- Even if the translator need halt only on promised inputs, it cannot
turn an ISS instance into an equivalent GES instance. -/
theorem no_iss_to_ges {K : ℝ} (hk : 1 < K) :
    ¬∃ T : ℕ →. ℕ, Partrec T ∧ ∀ a : Expr, Domain a → Nominal K a.eval →
      ∃ b : Expr, b.code ∈ T a.code ∧ Domain b ∧ (ISS a.eval ↔ GES b.eval) := by
  rintro ⟨T,hT,h⟩
  obtain ⟨a,ha,he⟩ := (iss_complete hk).lower.hard _ columns_complete.1
  choose b hb using fun e => h _ (he e).1 (he e).2.1
  have hc : Computable (fun e => (b e).code) := (hT.comp ha).of_eq_tot fun e => (hb e).1
  obtain ⟨p,hp,hp'⟩ := ges_complete.upper
  apply columns_not_sigmaThree
  apply sigmaTwo_sigmaThree
  exact sigmaTwo_comp hp hc (fun e =>
    (he e).2.2.trans ((hb e).2.2.trans (hp' _ (hb e).2.1).symm))

end Rates
