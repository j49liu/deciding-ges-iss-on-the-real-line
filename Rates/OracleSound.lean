import Rates.Oracle
import Mathlib.Computability.RecursiveIn

/-! Soundness of the uniform algorithm calculus for Mathlib oracle recursion.
The machine invariant specifies its output only on valid input codes. -/

noncomputable section
namespace Rates
open Encodable

namespace Standard
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {S : Set (ℕ →. ℕ)} {f : α → β} {g : β → γ}

def Realizes (S : Set (ℕ →. ℕ)) (f : α → β) : Prop :=
  ∃ F : ℕ →. ℕ, Nat.RecursiveIn S F ∧ ∀ a, encode (f a) ∈ F (encode a)

private theorem realize_part {u : α →. β} (h : Partrec u) :
    ∃ U : ℕ →. ℕ, Nat.RecursiveIn S U ∧ ∀ a b, b ∈ u a → encode b ∈ U (encode a) := by
  unfold Partrec at h
  refine ⟨_,h.recursiveIn,?_⟩
  intro a b hb
  simp only [Encodable.encodek,Part.coe_some,Part.bind_some]
  exact Part.mem_map encode hb

theorem Realizes.ordinary (h : Computable f) : Realizes S f := by
  obtain ⟨U,hU,h⟩ := realize_part (S := S) h.partrec
  exact ⟨U,hU,fun a => h a _ (Part.mem_some_iff.mpr rfl)⟩

theorem Realizes.compose (hg : Realizes S g) (hf : Realizes S f) :
    Realizes S (fun x => g (f x)) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨_,hG.comp hF,fun x => Part.mem_bind (hf x) (hg _)⟩

theorem Realizes.pair {g : α → γ} (hf : Realizes S f) (hg : Realizes S g) :
    Realizes S (fun x => (f x,g x)) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨_,hF.pair hG,fun x => ?_⟩
  change Nat.pair (encode (f x)) (encode (g x)) ∈
    (F (encode x)).bind (fun a => (G (encode x)).map (Nat.pair a))
  exact Part.mem_bind (hf x) (Part.mem_map _ (hg x))

theorem Realizes.finish {r : β →. γ} {u : α → γ} (hf : Realizes S f)
    (hr : Partrec r) (hu : ∀ x, u x ∈ r (f x)) : Realizes S u := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨R,hR,h⟩ := realize_part (S := S) hr
  exact ⟨_,hR.comp hF,fun x => Part.mem_bind (hf x) (h _ _ (hu x))⟩

theorem Realizes.loop {h : α × ℕ × β → β} (hf : Realizes S f) (hh : Realizes S h) :
    Realizes S (fun x : α × ℕ => Nat.rec (motive := fun _ => β)
      (f x.1) (fun n y => h (x.1,n,y)) x.2) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨H,hH,hh⟩ := hh
  refine ⟨_,hF.prec hH,?_⟩
  rintro ⟨a,n⟩
  rw [show encode (a,n) = Nat.pair (encode a) n by rfl,Nat.unpair_pair]
  induction n with
  | zero => exact hf a
  | succ n ih =>
    exact Part.mem_bind (g := fun i => H (Nat.pair (encode a) (Nat.pair n i))) ih
      (hh (a,n,_))

theorem Realizes.least {f : α × ℕ → Bool} {g : α → ℕ}
    (hf : Realizes S f) (h : ∀ a, f (a,g a) = true ∧ ∀ n < g a, f (a,n) = false) :
    Realizes S g := by
  let test : Bool → ℕ := fun b => bif b then 0 else 1
  have ht : Computable test := (Primrec.cond .id (.const 0) (.const 1)).to_comp
  obtain ⟨F,hF,he⟩ := (Realizes.ordinary ht).compose hf
  refine ⟨_,hF.rfind,fun a => Nat.mem_rfind.mpr ⟨?_,?_⟩⟩
  · have hh : 0 ∈ F (Nat.pair (encode a) (g a)) := by
      simpa only [(h a).1,test] using! he (a,g a)
    exact Part.mem_map (fun n => decide (n=0)) hh
  · intro k hk
    have hh : 1 ∈ F (Nat.pair (encode a) k) := by
      simpa only [(h a).2 k hk,test] using! he (a,k)
    exact Part.mem_map (fun n => decide (n=0)) hh

end Standard

theorem Algorithm.standard {I α β : Type} [Primcodable α] [Primcodable β]
    {O : I → ℕ → ℕ} {f : I → α → β} (h : Algorithm O f) (i : I) :
    Standard.Realizes {(O i : ℕ →. ℕ)} (f i) := by
  induction h with
  | base hf => exact .ordinary hf
  | query => exact ⟨_,.oracle _ (Set.mem_singleton _),fun _ => Part.mem_some_iff.mpr rfl⟩
  | pair _ _ hf hg => exact hf.pair hg
  | comp _ _ hf hg => exact hf.compose hg
  | finish _ hr hu hf => exact hf.finish hr (hu i)
  | loop _ _ hf hh => exact hf.loop hh
  | least _ h hf => exact hf.least (h i)

theorem Algorithm.computableIn {I : Type} {O f : I → ℕ → ℕ} (h : Algorithm O f) (i : I) :
    ComputableIn {(O i : ℕ →. ℕ)} (f i) := by
  obtain ⟨F,hF,hf⟩ := h.standard i
  exact RecursiveIn.iff_nat.mpr (hF.of_eq_tot hf)

end Rates
