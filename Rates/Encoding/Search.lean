import Rates.Encoding.Polynomial

/-! Effective witness recovery by unbounded search. Integer polynomial
evaluation is represented by a difference of two primitive recursive
natural-valued functions. -/

namespace Rates.Encoding

abbrev Triple := ℕ × ℕ × ℕ

variable {m : ℕ}

def Represents (P : Poly m) (U : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ e j n, (U e j n ↔ ∃ w, val P e j n w = 0) ∧
    ∀ v w, val P e j n v = 0 → val P e j n w = 0 → v = w

private theorem poly_zero {α ι : Type} [Primcodable α]
    (x : α → ι → ℕ) (hx : ∀ i, Primrec (fun a => x a i))
    (P : MvPolynomial ι ℤ) :
    PrimrecPred fun a => MvPolynomial.eval (fun i => (x a i : ℤ)) P = 0 := by
  have h : ∃ f g : α → ℕ, Primrec f ∧ Primrec g ∧
      ∀ a, MvPolynomial.eval (fun i => (x a i : ℤ)) P = (f a : ℤ) - g a := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine ⟨_,_,Primrec.const c.toNat,Primrec.const (-c).toNat,fun a => ?_⟩
      rw [MvPolynomial.eval_C]
      omega
    | add P Q hp hq =>
      obtain ⟨f,g,hf,hg,h⟩ := hp
      obtain ⟨u,v,hu,hv,h'⟩ := hq
      refine ⟨_,_,Primrec.nat_add.comp hf hu,Primrec.nat_add.comp hg hv,fun a => ?_⟩
      rw [map_add,h,h',Nat.cast_add,Nat.cast_add]
      ring
    | mul_X P i hp =>
      obtain ⟨f,g,hf,hg,h⟩ := hp
      refine ⟨_,_,Primrec.nat_mul.comp hf (hx i),Primrec.nat_mul.comp hg (hx i),fun a => ?_⟩
      rw [map_mul,h,MvPolynomial.eval_X,Nat.cast_mul,Nat.cast_mul]
      ring
  obtain ⟨f,g,hf,hg,he⟩ := h
  exact (Primrec.eq.comp hf hg).of_eq fun a => by simp [he,sub_eq_zero]

abbrev Query (m : ℕ) := Triple × (Fin m → ℕ)

theorem eval_prim (P : Poly m) :
    PrimrecPred (fun a : Query m => val P a.1.1 a.1.2.1 a.1.2.2 a.2 = 0) := by
  let x : Query m → Fin 3 ⊕ Fin m → ℕ := fun a =>
    Sum.elim ![a.1.1,a.1.2.1,a.1.2.2] a.2
  have hx : ∀ i, Primrec (fun a => x a i) := by
    intro i
    cases i with
    | inl i =>
      fin_cases i
      · exact Primrec.fst.comp Primrec.fst
      · exact Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      · exact Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    | inr i => exact Primrec.fin_app.comp Primrec.snd (.const i)
  refine (poly_zero x hx P).of_eq ?_
  intro a
  have he : (fun i => (x a i : ℤ)) =
      Sum.elim (fun i => (![a.1.1,a.1.2.1,a.1.2.2] i : ℤ)) (fun i => (a.2 i : ℤ)) := by
    funext i
    cases i <;> rfl
  rw [he]
  rfl

section
variable {α β : Type} [Primcodable α] [Primcodable β] [Zero β]

private def test (r : α × β → Prop) [DecidablePred r] (x : α) (t : ℕ) : Option β :=
  let y := (Encodable.decode (α := β) t).getD 0
  if r (x,y) then some y else none

private theorem search_partrec {r : α × β → Prop} [DecidablePred r]
    (h : PrimrecPred r) : Partrec (fun a => Nat.rfindOpt (test r a)) := by
  have hc : Primrec (fun a : α × ℕ => (Encodable.decode (α := β) a.2).getD 0) :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (.const 0)
  have ht : Primrec₂ (test r) :=
    Primrec.ite (h.comp (Primrec.fst.pair hc)) (Primrec.option_some.comp hc) (.const none)
  exact Partrec.rfindOpt ht.to_comp

omit [Primcodable α] in
private theorem search_found {r : α × β → Prop} [DecidablePred r]
    {x : α} {y : β} (hy : r (x,y)) (hu : ∀ z, r (x,z) → z = y) :
    y ∈ Nat.rfindOpt (test r x) := by
  have hd : (Nat.rfindOpt (test r x)).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode y,y,?_⟩
    simp [test,hy]
  obtain ⟨t,ht⟩ := Nat.rfindOpt_spec (show (Nat.rfindOpt (test r x)).get hd ∈
    Nat.rfindOpt (test r x) from ⟨hd,rfl⟩)
  refine ⟨hd,hu _ ?_⟩
  unfold test
  unfold test at ht
  dsimp only at ht ⊢
  split at ht
  · rwa [← Option.mem_some_iff.mp ht]
  · simp at ht
end

def findWitness (P : Poly m) (x : Triple) : Part (Fin m → ℕ) :=
  Nat.rfindOpt (test (fun a : Query m => val P a.1.1 a.1.2.1 a.1.2.2 a.2 = 0) x)

theorem witness_partrec (P : Poly m) : Partrec (findWitness P) :=
  search_partrec (eval_prim P)

theorem witness_found {P : Poly m} {U : ℕ → ℕ → ℕ → Prop} (hP : Represents P U)
    {e j n : ℕ} {w : Fin m → ℕ} (hw : val P e j n w = 0) :
    w ∈ findWitness P (e,j,n) :=
  search_found (r := fun a : Query m => val P a.1.1 a.1.2.1 a.1.2.2 a.2 = 0)
    hw (fun _ hv => (hP e j n).2 _ _ hv hw)

end Rates.Encoding
