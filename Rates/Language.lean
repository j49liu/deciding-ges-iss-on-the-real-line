import Rates.Slow
import Rates.Compact

/-! # Input grammar and uniform specialization of an integer parameter -/
noncomputable section
namespace Rates
open Scalar Scalar.Expr.Compiler

def xp : ℕ → Expr
  | 0 => .nat 1
  | j+1 => (xp j).mul .var

theorem xp_spec (j : ℕ) : (xp j).Everywhere ∧ ∀ x, (xp j).eval x = x^j := by
  induction j with
  | zero => exact ⟨fun _ => trivial,fun x => by simp [xp,Expr.eval]⟩
  | succ j ih => exact ⟨fun x => ⟨ih.1 x,trivial⟩,fun x => by simp [xp,Expr.eval,ih.2,pow_succ]⟩

inductive Formula : Expr → Prop
  | nat (n : ℕ) : Formula (.nat n)
  | var : Formula .var
  | sine (j : ℕ) (hj : 0 < j) : Formula (.sin (xp j))
  | nested (j : ℕ) (hj : 0 < j) : Formula (.sin (.mul .var (.sin (xp j))))
  | add {a b} (ha : Formula a) (hb : Formula b) : Formula (.add a b)
  | sub {a b} (ha : Formula a) (hb : Formula b) : Formula (.sub a b)
  | mul {a b} (ha : Formula a) (hb : Formula b) : Formula (.mul a b)

def Domain (a : Expr) := Formula a ∧ a.eval 0 = 0

theorem Formula.spec {a} (h : Formula a) : a.Everywhere ∧ Restricted (fun _ => a.eval) := by
  induction h with
  | nat n => exact ⟨fun _ => trivial,.natCast n⟩
  | var => exact ⟨fun _ => trivial,.time⟩
  | sine j hj =>
    refine ⟨(xp_spec j).1,?_⟩
    simpa [Expr.eval,(xp_spec j).2] using Restricted.sin j hj
  | nested j hj =>
    refine ⟨fun x => ⟨trivial,(xp_spec j).1 x⟩,?_⟩
    simpa [Expr.eval,(xp_spec j).2] using Restricted.nested j hj
  | add _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.add j.2⟩
  | sub _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.sub j.2⟩
  | mul _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.mul j.2⟩

theorem Domain.lip {a} (h : Domain a) : LocallyLipschitz a.eval :=
  h.1.spec.2.locLip 0
theorem Domain.entire {a} (h : Domain a) : EntireExtension a.eval :=
  h.1.spec.2.sineRing.entire_diag 0


theorem Restricted.codes {F} (h : Restricted F) :
    ∃ a : ℕ → Expr, Primrec (fun e => (a e).code) ∧
      ∀ e, Formula (a e) ∧ (a e).eval = F e := by
  induction h with
  | const z =>
    refine ⟨fun _ => .sub (.nat z.toNat) (.nat (-z).toNat), .const _,fun e =>
      ⟨.sub (.nat _) (.nat _), funext fun x => ?_⟩⟩
    have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
    push_cast at he
    exact he
  | param => exact ⟨Expr.nat,tag_pr 0,fun _ => ⟨.nat _,rfl⟩⟩
  | time => exact ⟨fun _ => .var,.const _,fun _ => ⟨.var,rfl⟩⟩
  | sin j hj =>
    exact ⟨fun _ => .sin (xp j),.const _,fun _ =>
      ⟨.sine j hj,funext fun x => by simp [Expr.eval,(xp_spec j).2]⟩⟩
  | nested j hj =>
    exact ⟨fun _ => .sin (.mul .var (.sin (xp j))),.const _,fun _ =>
      ⟨.nested j hj,funext fun x => by simp [Expr.eval,(xp_spec j).2]⟩⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ha'⟩ := i
    obtain ⟨b,hb,hb'⟩ := j
    exact ⟨fun e => .add (a e) (b e),(bin_pr 2).comp ha hb,fun e =>
      ⟨.add (ha' e).1 (hb' e).1,funext fun x => by simp [Expr.eval,(ha' e).2,(hb' e).2]⟩⟩
  | mul _ _ i j =>
    obtain ⟨a,ha,ha'⟩ := i
    obtain ⟨b,hb,hb'⟩ := j
    exact ⟨fun e => .mul (a e) (b e),(bin_pr 4).comp ha hb,fun e =>
      ⟨.mul (ha' e).1 (hb' e).1,funext fun x => by simp [Expr.eval,(ha' e).2,(hb' e).2]⟩⟩

def Promises (f : ℝ → ℝ) : Prop :=
  Function.Odd f ∧ HasDerivAt f (-1) 0 ∧ Inward f

def PiOne (p : ℕ → Prop) := REPred fun e => ¬ p e
abbrev Property := (ℝ → ℝ) → Prop
abbrev Class := (ℕ → Prop) → Prop

def UpperBound (C : Class) (P : Property) :=
  ∃ p, C p ∧ ∀ a : Expr, Domain a → (p a.code ↔ P a.eval)

def Hard (C : Class) (D P : Property) : Prop :=
  ∀ p, C p → ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
    ∀ e, Domain (a e) ∧ D (a e).eval ∧ (p e ↔ P (a e).eval)

def FixedHard (C : Class) (D P : Property) : Prop :=
  ∃ F, Restricted F ∧ (∀ e, F e 0 = 0 ∧ D (F e)) ∧
    ∀ p, C p → ∃ u : ℕ → ℕ, Computable u ∧ ∀ e, p e ↔ P (F (u e))

theorem FixedHard.hard {C D P} (h : FixedHard C D P) : Hard C D P := by
  obtain ⟨F,hf,hd,hr⟩ := h
  obtain ⟨a,ha,ha'⟩ := hf.codes
  intro p hp
  obtain ⟨u,hu,h⟩ := hr _ hp
  refine ⟨fun e => a (u e),ha.to_comp.comp hu,fun e => ?_⟩
  exact ⟨⟨(ha' _).1,by rw [(ha' _).2,(hd _).1]⟩,by rw [(ha' _).2]; exact (hd _).2,
    by rw [(ha' _).2]; exact h e⟩

structure Complete (C : Class) (D P : Property) : Prop where
  upper : UpperBound C P
  lower : FixedHard C D P

end Rates
