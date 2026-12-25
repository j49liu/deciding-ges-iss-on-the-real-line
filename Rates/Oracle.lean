import Scalar.Hierarchy
/-!
# Uniform oracle algorithms

The index type is arbitrary and has no coding instance. A program can learn about
the index only through the named oracle. The operations are ordinary computation,
a query, pairing, substitution, iteration, and minimization. A partial recursive
postprocessor must be defined on all the answers it receives.
-/
namespace Rates
open Classical
variable {I J α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

inductive Algorithm (O : I → ℕ → ℕ) :
    {α β : Type} → [Primcodable α] → [Primcodable β] → (I → α → β) → Prop where
  | base {α β : Type} [Primcodable α] [Primcodable β] {f : α → β} (hf : Computable f) :
      Algorithm O (fun _ => f)
  | query : Algorithm O O
  | pair {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {f : I → α → β} {g : I → α → γ}
      (hf : Algorithm O f) (hg : Algorithm O g) : Algorithm O (fun i x => (f i x,g i x))
  | comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {f : I → β → γ} {g : I → α → β}
      (hf : Algorithm O f) (hg : Algorithm O g) : Algorithm O (fun i x => f i (g i x))
  | finish {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
      {f : I → α → β} {g : β →. γ} {h : I → α → γ}
      (hf : Algorithm O f) (hg : Partrec g) (hs : ∀ i x, h i x ∈ g (f i x)) : Algorithm O h
  | loop {α β : Type} [Primcodable α] [Primcodable β] {f : I → α → β} {g : I → α × ℕ × β → β}
      (hf : Algorithm O f) (hg : Algorithm O g) :
      Algorithm O (fun i (x : α × ℕ) => Nat.rec (motive := fun _ => β) (f i x.1) (fun n y => g i (x.1,n,y)) x.2)
  | least {α : Type} [Primcodable α] {f : I → α × ℕ → Bool} {g : I → α → ℕ}
      (hf : Algorithm O f) (h : ∀ i x, f i (x,g i x) = true ∧ ∀ n < g i x, f i (x,n) = false) :
      Algorithm O g

namespace Algorithm
variable {O : I → ℕ → ℕ} {P : J → ℕ → ℕ} {f : I → α → β}

theorem ordinary (h : Algorithm O f) (i : I) (ho : Computable (O i)) : Computable (f i) := by
  induction h with
  | base hf => exact hf
  | query => exact ho
  | pair _ _ h k => exact h.pair k
  | comp _ _ h k => exact h.comp k
  | finish _ hg hs hi => exact (hg.comp hi).of_eq_tot (hs i)
  | @loop α β _ _ f g _ _ h k =>
    exact Computable.nat_rec (h := fun a b => g i (a.1,b)) Computable.snd
      (h.comp .fst) (k.comp ((Computable.fst.comp .fst).pair .snd)).to₂
  | @least α _ f g _ h hi =>
    have hp : Partrec (fun a => Nat.rfind (fun n => Part.some (f i (a,n)))) :=
      Partrec.rfind hi.partrec
    exact hp.of_eq_tot fun x => Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (h i x).1.symm,fun {_} hn => Part.mem_some_iff.mpr ((h i x).2 _ hn).symm⟩

theorem pr {g : α → β} (h : Primrec g) : Algorithm O (fun _ => g) := .base h.to_comp
theorem const (b : β) : Algorithm O (fun _ (_ : α) => b) := pr (.const b)
theorem id : Algorithm O (fun _ (x : α) => x) := pr .id
theorem fst : Algorithm O (fun _ (x : α × β) => x.1) := pr .fst
theorem snd : Algorithm O (fun _ (x : α × β) => x.2) := pr .snd
theorem of_eq (hf : Algorithm O f) {g : I → α → β}
    (he : ∀ i x, f i x = g i x) : Algorithm O g := by
  rwa [show g = f by funext i x; exact (he i x).symm]

theorem map (hf : Algorithm O f) {g : β → γ} (hg : Primrec g) :
    Algorithm O (fun i x => g (f i x)) := (pr hg).comp hf

theorem parameter (h : Algorithm O f) (s : J → δ → I)
    (ho : Algorithm P fun j (x : δ × ℕ) => O (s j x.1) x.2) :
    Algorithm P (fun j (x : δ × α) => f (s j x.1) x.2) := by
  induction h with
  | base hf => exact (.comp (.base hf) .snd)
  | query => exact ho
  | pair _ _ i k => exact i.pair k
  | comp _ _ i k => exact i.comp (fst.pair k)
  | finish _ hg hs hi => exact hi.finish hg (fun _ _ => hs _ _)
  | @loop α β _ _ f g _ _ hi hk =>
    let u (x : (δ × α) × ℕ × β) := (x.1.1,x.1.2,x.2)
    have hu : Primrec u := (Primrec.fst.comp .fst).pair
      (((Primrec.snd.comp .fst)).pair .snd)
    let v (x : δ × α × ℕ) := ((x.1,x.2.1),x.2.2)
    have hv : Primrec v := (Primrec.fst.pair (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)
    exact (hi.loop (hk.comp (pr hu))).comp (pr hv)
  | @least α _ f g _ h hi =>
    have hu : Primrec (fun z : (δ × α) × ℕ => (z.1.1,z.1.2,z.2)) :=
      (Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd)
    exact (hi.comp (pr hu)).least (fun _ _ => h _ _)

theorem reindex (h : Algorithm O f) (s : J → I)
    (ho : Algorithm P (fun j => O (s j))) : Algorithm P (fun j => f (s j)) :=
  (h.parameter (fun j (_ : Unit) => s j) (ho.comp .snd)).comp ((const ()).pair id)

theorem tabulate {g : I → ℕ → β} (h : Algorithm O g) :
    Algorithm O (fun i n => (List.range n).map (g i)) := by
  have hstep : Algorithm O (fun i (z : Unit × ℕ × List β) => z.2.2 ++ [g i z.2.1]) :=
    ((snd.comp snd).pair (h.comp (fst.comp snd))).map Primrec.list_concat
  have htab := (loop (const ([] : List β)) hstep).comp ((const ()).pair id)
  apply htab.of_eq
  intro i n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,← ih]; rfl

theorem find {R : I → α → ℕ → Prop}
    (h : Algorithm O (fun i (z : α × ℕ) => decide (R i z.1 z.2)))
    (hR : ∀ i a, ∃ n, R i a n) :
    ∃ g, Algorithm O g ∧ ∀ i a, R i a (g i a) := by
  let g i a := Nat.find (hR i a)
  refine ⟨g,h.least ?_,fun i a => Nat.find_spec (hR i a)⟩
  exact fun i a => ⟨decide_eq_true (Nat.find_spec _),fun _ hn => decide_eq_false (Nat.find_min _ hn)⟩

theorem many_one (hf : Algorithm O f) {g : γ → α} (hg : Primrec g) :
    Algorithm O (fun i x => f i (g x)) := hf.comp (pr hg)
end Algorithm

/-- Natural-valued answers to membership queries. -/
noncomputable def bit (A : ℕ → Prop) (n : ℕ) : ℕ := if A n then 1 else 0

theorem bit_one {A n} : bit A n = 1 ↔ A n := by simp [bit]

def Decides (O : I → ℕ → ℕ) (A : I → ℕ → Prop) : Prop :=
  Algorithm O (fun i => bit (A i))

theorem bit_computable (A : ℕ → Prop) : Computable (bit A) ↔ ComputablePred A := by
  constructor
  · intro h
    have he : PrimrecPred (fun n : ℕ => n = 1) := Primrec.eq.comp .id (.const 1)
    exact Computable.computablePred ((he.decide.to_comp.comp h).of_eq
      (g := fun n => decide (A n)) fun _ => by simp [bit_one])
  · intro h
    exact ComputablePred.ite (.const 1) (.const 0) h

theorem Decides.semi {O : I → ℕ → ℕ} (h : Decides O (fun _ => Scalar.Machine.Predicate))
    {p : α → Prop} (hp : REPred p) : Algorithm O (fun _ x => decide (p x)) := by
  obtain ⟨b,hb,he⟩ := Scalar.bounded_matrix hp
  unfold Decides at h
  exact ((h.many_one hb).map (Primrec.eq.comp .id (.const 1)).decide).of_eq
    (fun i a => by simp [bit_one,he])

end Rates
