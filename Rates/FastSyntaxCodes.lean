import Rates.Language
import Rates.FastSyntax

/-! # Uniform coding of division-free exponential expressions -/

noncomputable section
namespace Rates
open Scalar Scalar.Expr.Compiler

inductive ExpFormula : Expr → Prop
  | nat (n : ℕ) : ExpFormula (.nat n)
  | var : ExpFormula .var
  | add {a b} (ha : ExpFormula a) (hb : ExpFormula b) : ExpFormula (.add a b)
  | sub {a b} (ha : ExpFormula a) (hb : ExpFormula b) : ExpFormula (.sub a b)
  | mul {a b} (ha : ExpFormula a) (hb : ExpFormula b) : ExpFormula (.mul a b)
  | sin {a} (ha : ExpFormula a) : ExpFormula (.sin a)
  | exp {a} (ha : ExpFormula a) : ExpFormula (.exp a)

def ExpDomain (a : Expr) := ExpFormula a ∧ a.eval 0 = 0

theorem ExpFormula.spec {a} (h : ExpFormula a) : a.Everywhere ∧ Exponential (fun _ => a.eval) := by
  induction h with
  | nat n => exact ⟨fun _ => trivial,(Restricted.natCast n).exponential⟩
  | var => exact ⟨fun _ => trivial,.time⟩
  | add _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.add j.2⟩
  | sub _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.sub j.2⟩
  | mul _ _ i j => exact ⟨fun x => ⟨i.1 x,j.1 x⟩,i.2.mul j.2⟩
  | sin _ i => exact ⟨i.1,i.2.sin⟩
  | exp _ i => exact ⟨i.1,i.2.exp⟩

theorem ExpDomain.lip {a} (h : ExpDomain a) : LocallyLipschitz a.eval :=
  (h.1.spec.2.analytic 0).contDiff.locallyLipschitz
theorem ExpDomain.entire {a} (h : ExpDomain a) : EntireExtension a.eval :=
  h.1.spec.2.entire 0


theorem Exponential.codes {F} (h : Exponential F) :
    ∃ a : ℕ → Expr, Primrec (fun e => (a e).code) ∧
      ∀ e, ExpFormula (a e) ∧ (a e).eval = F e := by
  induction h with
  | const z =>
    refine ⟨fun _ => .sub (.nat z.toNat) (.nat (-z).toNat), .const _,fun e =>
      ⟨.sub (.nat _) (.nat _), funext fun x => ?_⟩⟩
    have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
    push_cast at he
    exact he
  | param => exact ⟨Expr.nat,tag_pr 0,fun _ => ⟨.nat _,rfl⟩⟩
  | time => exact ⟨fun _ => .var,.const _,fun _ => ⟨.var,rfl⟩⟩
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
  | sin _ i =>
    obtain ⟨a,ha,ha'⟩ := i
    exact ⟨fun e => .sin (a e),(tag_pr 6).comp ha,fun e =>
      ⟨.sin (ha' e).1,funext fun x => by simp [Expr.eval,(ha' e).2]⟩⟩
  | exp _ i =>
    obtain ⟨a,ha,ha'⟩ := i
    exact ⟨fun e => .exp (a e),(tag_pr 7).comp ha,fun e =>
      ⟨.exp (ha' e).1,funext fun x => by simp [Expr.eval,(ha' e).2]⟩⟩

end Rates
