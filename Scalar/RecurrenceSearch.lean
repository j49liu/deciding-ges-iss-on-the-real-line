import Scalar.Hierarchy

/-! # Closure of enumerable predicates under the finite searches in a certificate -/

namespace Scalar.Tail.Search

open Machine Primrec Denumerable

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem pre {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Primrec f) :
    REPred (fun a => p (f a)) := Partrec.comp hp hf.to_comp

theorem both {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun a => p a ∧ q a) := by
  obtain ⟨f,hf,h₁⟩ := bounded_matrix hp
  obtain ⟨g,hg,h₂⟩ := bounded_matrix hq
  let P (a : α) (n : ℕ) := BoundedTrace (f a) n ∧ BoundedTrace (g a) n
  have hP : PrimrecPred (fun a : α × ℕ => P a.1 a.2) :=
    (boundedTrace_primrecRel.comp (hf.comp .fst) .snd).and
      (boundedTrace_primrecRel.comp (hg.comp .fst) .snd)
  apply (exists_re (P := P) hP.computablePred).of_eq
  intro a
  rw [h₁,h₂,predicate_iff_exists_bound,predicate_iff_exists_bound]
  constructor
  · rintro ⟨n,h,k⟩
    exact ⟨⟨n,h⟩,n,k⟩
  · rintro ⟨⟨n,h⟩,m,k⟩
    exact ⟨max n m,boundedTrace_mono (le_max_left ..) h,boundedTrace_mono (le_max_right ..) k⟩

theorem someP {γ : Type} [Denumerable γ] {P : α → γ → Prop}
    (hp : REPred fun a : α × γ => P a.1 a.2) :
    REPred (fun a => ∃ x, P a x) := by
  obtain ⟨f,hf,h⟩ := bounded_matrix hp
  let W (a : α) (n : ℕ) := BoundedTrace (f (a,ofNat γ n.unpair.1)) n.unpair.2
  have hw : PrimrecRel W :=
    boundedTrace_primrecRel.comp
      (hf.comp (Primrec.fst.pair ((Primrec.ofNat γ).comp (fst.comp (unpair.comp snd)))))
      (snd.comp (unpair.comp snd))
  apply (exists_re (P := W) hw.computablePred).of_eq
  intro a
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨_,(h (a,ofNat γ n.unpair.1)).mpr (boundedTrace_sound hn)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨k,hk⟩ := (predicate_iff_exists_bound _).mp ((h (a,x)).mp hx)
    exact ⟨Nat.pair (Encodable.encode x) k,by simpa only [W,Nat.unpair_pair,ofNat_encode] using hk⟩

private theorem allList {P : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (h : PrimrecPred fun x : α × β => P x.1 x.2) : PrimrecPred (fun a => ∀ b ∈ l a, P a b) := by
  classical
  let F (a : α) (y : β × Bool) := decide (P a y.1) && y.2
  have hF : Primrec₂ F := Primrec.and.comp (h.decide.comp (Primrec.fst.pair (fst.comp snd))) (snd.comp snd)
  have he (a : α) (xs : List β) : xs.foldr (fun b s => F a (b,s)) true = true ↔ ∀ b ∈ xs, P a b := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      rw [List.foldr_cons,List.forall_mem_cons]
      change (decide (P a b) && _) = true ↔ _
      rw [Bool.and_eq_true,decide_eq_true_iff,ih]
  exact (Primrec.eq.comp (list_foldr hl (const true) hF) (const true)).of_eq fun a => he a (l a)

theorem every {P : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (hp : REPred fun x : α × β => P x.1 x.2) : REPred (fun a => ∀ b ∈ l a, P a b) := by
  obtain ⟨f,hf,h⟩ := bounded_matrix hp
  let W (a : α) (n : ℕ) := ∀ b ∈ l a, BoundedTrace (f (a,b)) n
  have hw : PrimrecRel W := allList (P := fun (x : α × ℕ) b => BoundedTrace (f (x.1,b)) x.2)
    (hl.comp fst) (boundedTrace_primrecRel.comp
      (hf.comp ((fst.comp fst).pair snd)) (snd.comp fst))
  apply (exists_re (P := W) hw.computablePred).of_eq
  intro a
  constructor
  · rintro ⟨n,hn⟩ b hb
    exact (h (a,b)).mpr (boundedTrace_sound (hn b hb))
  · intro hh
    have he (xs : List β) (hx : ∀ b ∈ xs, P a b) :
        ∃ n, ∀ b ∈ xs, BoundedTrace (f (a,b)) n := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons b xs ih =>
        rw [List.forall_mem_cons] at hx
        obtain ⟨n,hn⟩ := ih hx.2
        obtain ⟨m,hm⟩ := (predicate_iff_exists_bound _).mp ((h (a,b)).mp hx.1)
        refine ⟨max n m,?_⟩
        rw [List.forall_mem_cons]
        exact ⟨boundedTrace_mono (le_max_right ..) hm,fun c hc =>
          boundedTrace_mono (le_max_left ..) (hn c hc)⟩
    exact he _ hh

end Scalar.Tail.Search
