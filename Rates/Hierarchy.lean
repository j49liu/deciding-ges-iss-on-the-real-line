import Scalar.Hierarchy

/-! Uniform reductions for third-level index sets. -/

namespace Rates
open Scalar

def SigmaThree (p : ℕ → Prop) : Prop :=
  ∃ R : ℕ → Prop, Scalar.PiTwo R ∧ ∀ e, p e ↔ ∃ i, R (Nat.pair e i)

def PiThree (p : ℕ → Prop) : Prop := SigmaThree (fun e => ¬ p e)

theorem finite_columns {p : ℕ → Prop} (hp : PiThree p) :
    ∃ U : ℕ → ℕ → ℕ → Prop,
      (REPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2) ∧
      ∀ e, p e ↔ ∀ j, Set.Finite {n | U e j n} := by
  obtain ⟨R,hR,h⟩ := hp
  obtain ⟨W,hW,hw⟩ := finite_sections hR
  refine ⟨fun e j => W (Nat.pair e j),?_,?_⟩
  · have hf : Primrec (fun z : ℕ × ℕ × ℕ => (Nat.pair z.1 z.2.1,z.2.2)) :=
      (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)
    exact Partrec.comp (show REPred _ from hW) hf.to_comp
  · intro e
    simp only [← hw, ← not_exists, ← h, not_not]

theorem first_entry {A : ℕ → ℕ → Prop} (hA : Scalar.Enumerable A) :
    ∃ U : ℕ → ℕ → ℕ → Prop,
      (PrimrecPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2) ∧
      (∀ e j, A e j ↔ ∃ n, U e j n) ∧ ∀ e j n m, U e j n → U e j m → n=m := by
  obtain ⟨b,hb,hr⟩ := bounded_matrix (p := fun a : ℕ × ℕ => A a.1 a.2) hA
  refine ⟨fun e j => Machine.First (b (e,j)),?_,?_,fun _ _ _ _ => Machine.first_unique⟩
  · exact Machine.first_primrec.comp (hb.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  · exact fun e j => (hr (e,j)).trans (Machine.halts_iff_first _)


namespace Diagonal
open Encodable Denumerable Nat.Partrec Nat.Partrec.Code

/-- A witness s gives a time bound and a cell of column j on which program
j returns false. We put the first such cell into the set. -/
def reject (j s : ℕ) : Prop :=
  evaln s.unpair.1 (ofNat Code j) (Nat.pair j s.unpair.2) = some (encode false)

def first (j s : ℕ) : Prop :=
  reject j s ∧ ∀ t < s, ¬reject j t

theorem first_prim : PrimrecRel first := by
  have h : PrimrecRel reject := Primrec.eq.comp
    (primrec_evaln.comp
      ((((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).pair
        ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec₂.natPair.comp Primrec.fst ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd))))
    (.const (some (encode false)))
  have hn : PrimrecRel (fun t j => ¬reject j t) := PrimrecPred.not h.swap
  exact PrimrecPred.and h hn.forall_lt.swap

theorem first_finite (j : ℕ) : Set.Finite {s | first j s} := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  exact le_antisymm (le_of_not_gt (fun h => hs.2 _ h ht.1))
    (le_of_not_gt (fun h => ht.2 _ h hs.1))

variable (U : ℕ → ℕ → ℕ → Prop)

/-- The ordinary entries form an initial segment governed by all columns
up to j. The single extra entry rules out the j-th candidate decider. -/
def column (e j k : ℕ) : Prop :=
  (∃ i n, i ≤ j ∧ k ≤ n ∧ U e i n) ∨ (∃ s, first j s ∧ s.unpair.2 = k)

def sectionSet (e x : ℕ) : Prop := column U e x.unpair.1 x.unpair.2

private abbrev Triple := ℕ × ℕ × ℕ

private def matrix (b : Triple → ℕ) (x : ℕ × ℕ) (w : ℕ) : Prop :=
  (w.unpair.1 ≤ x.2.unpair.1 ∧ x.2.unpair.2 ≤ w.unpair.2.unpair.1 ∧
    Machine.BoundedTrace (b (x.1,w.unpair.1,w.unpair.2.unpair.1)) w.unpair.2.unpair.2) ∨
  (first x.2.unpair.1 w ∧ w.unpair.2 = x.2.unpair.2)

private theorem matrix_prim {b : Triple → ℕ} (hb : Primrec b) : PrimrecRel (matrix b) := by
  have hx : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec fun z : (ℕ × ℕ) × ℕ => z.2.unpair := Primrec.unpair.comp Primrec.snd
  have hn := Primrec.unpair.comp (Primrec.snd.comp hw)
  exact PrimrecPred.or
    ((Primrec.nat_le.comp (Primrec.fst.comp hw) (Primrec.fst.comp hx)).and
      ((Primrec.nat_le.comp (Primrec.snd.comp hx) (Primrec.fst.comp hn)).and
        (Machine.boundedTrace_primrecRel.comp
          (hb.comp ((Primrec.fst.comp Primrec.fst).pair
            ((Primrec.fst.comp hw).pair (Primrec.fst.comp hn)))) (Primrec.snd.comp hn))))
    ((first_prim.comp (Primrec.fst.comp hx) Primrec.snd).and
      (Primrec.eq.comp (Primrec.snd.comp hw) (Primrec.snd.comp hx)))

theorem enumerable (hU : REPred (fun z : Triple => U z.1 z.2.1 z.2.2)) :
    Scalar.Enumerable (sectionSet U) := by
  obtain ⟨b,hb,hr⟩ := bounded_matrix hU
  refine (exists_re (P := matrix b) (PrimrecPred.computablePred (matrix_prim hb))).of_eq ?_
  intro x
  constructor
  · rintro ⟨w,h|h⟩
    · exact Or.inl ⟨_,_,h.1,h.2.1,(hr _).mpr (Machine.boundedTrace_sound h.2.2)⟩
    · exact Or.inr ⟨_,h⟩
  · rintro (⟨i,n,hi,hn,hu⟩ | ⟨s,hs⟩)
    · obtain ⟨t,ht⟩ := (Machine.predicate_iff_exists_bound _).mp ((hr (x.1,i,n)).mp hu)
      exact ⟨Nat.pair i (Nat.pair n t),Or.inl (by simp [hi,hn,ht])⟩
    · exact ⟨s,Or.inr hs⟩

private theorem finite_column {e j : ℕ}
    (h : ∀ i ≤ j, Set.Finite {n | U e i n}) : Set.Finite {k | column U e j k} := by
  obtain ⟨N,hN⟩ := ((Set.finite_Iic j).biUnion (fun i hi => h i hi)).bddAbove
  refine ((Set.finite_Iic N).union ((first_finite j).image (fun s => s.unpair.2))).subset ?_
  rintro k (⟨i,n,hi,hn,hu⟩ | he)
  · exact Or.inl (hn.trans (hN (Set.mem_iUnion₂.mpr ⟨i,hi,hu⟩)))
  · exact Or.inr he

private theorem finite_prim {s : Set ℕ} (h : s.Finite) : PrimrecPred fun x => x ∈ s := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const (1:ℕ))).of_eq (by simp)
  | @insert a s ha hs ih => exact (Primrec.eq.comp Primrec.id (.const a)).or ih

private theorem computable {e : ℕ} (h : ∃ i, Set.Infinite {n | U e i n}) :
    ComputablePred (sectionSet U e) := by
  classical
  let j := Nat.find h
  have hj : Set.Infinite {n | U e j n} := Nat.find_spec h
  have hf : ∀ i < j, Set.Finite {k | column U e i k} := by
    intro i hi
    apply finite_column
    intro r hr
    by_contra hn
    exact Nat.find_min h (lt_of_le_of_lt hr hi) hn
  have hs := (Set.finite_Iio j).biUnion (fun i hi => (hf i hi).image (Nat.pair i))
  have hp := (Primrec.nat_le.comp (.const j) (Primrec.fst.comp Primrec.unpair)).or (finite_prim hs)
  refine hp.computablePred.of_eq ?_
  intro x
  constructor
  · rintro (hx|hx)
    · obtain ⟨k,hk,hk'⟩ := hj.exists_gt x.unpair.2
      exact Or.inl ⟨j,k,hx,hk'.le,hk⟩
    · obtain ⟨i,_,n,hn,rfl⟩ := Set.mem_iUnion₂.mp hx
      simpa [sectionSet] using hn
  · intro hx
    rcases le_or_gt j x.unpair.1 with hle|hlt
    · exact Or.inl hle
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,hlt,x.unpair.2,hx,Nat.pair_unpair _⟩)

private theorem infinite {e : ℕ} (h : ComputablePred (sectionSet U e)) :
    ∃ i, Set.Infinite {n | U e i n} := by
  classical
  by_contra! hf
  have hd := Computable.encode.comp h.decide
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hd.partrec)
  let j := encode c
  obtain ⟨K,hK⟩ := (finite_column U (e := e) (j := j)
    (fun i _ => hf i)).bddAbove
  have hn : ¬sectionSet U e (Nat.pair j (K+1)) := by
    intro ha
    apply Nat.not_succ_le_self K
    apply hK
    simpa [sectionSet] using ha
  have hy : encode false ∈ (ofNat Code j).eval (Nat.pair j (K+1)) := by
    simp [j,hc,hn]
  obtain ⟨t,ht⟩ := evaln_complete.mp hy
  have he : ∃ s, reject j s := ⟨Nat.pair t (K+1),by simpa [reject] using ht⟩
  let s := Nat.find he
  have hs : first j s := ⟨Nat.find_spec he,fun _ hi => Nat.find_min he hi⟩
  have hs' : sectionSet U e (Nat.pair j s.unpair.2) := by
    simp only [sectionSet, Nat.unpair_pair]
    exact Or.inr ⟨s,hs,rfl⟩
  have ht' : encode false ∈ (ofNat Code j).eval (Nat.pair j s.unpair.2) :=
    evaln_sound hs.1
  simp [j,hc,hs'] at ht'

end Diagonal

/-- A section of a c.e. relation is computable exactly on the given
Σ₃ set. The proof diagonalizes against one candidate decider per column. -/
theorem rec_sections {p : ℕ → Prop} (hp : SigmaThree p) :
    ∃ A, Scalar.Enumerable A ∧ ∀ e, p e ↔ ComputablePred (A e) := by
  have hn : PiThree (fun e => ¬p e) := by simpa [PiThree] using hp
  obtain ⟨U,hU,h⟩ := finite_columns hn
  refine ⟨Diagonal.sectionSet U,Diagonal.enumerable U hU,fun e => ?_⟩
  have he : p e ↔ ∃ i, Set.Infinite {n | U e i n} := by
    simpa only [not_not,not_forall,Set.Infinite] using not_congr (h e)
  exact he.trans ⟨Diagonal.computable U,Diagonal.infinite U⟩

end Rates
