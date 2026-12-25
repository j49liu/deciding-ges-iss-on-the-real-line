import Rates.FastSyntax
import Rates.Compact

/-!
# Logarithmic expressions

The logarithm uses the final unary tag of the scalar syntax. Only
syntactic folds are shared with the exponential language. Evaluation
and the positivity requirement at each logarithm are defined here.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler

inductive LogExpr where
  | nat (n : ℕ)
  | var
  | add (a b : LogExpr)
  | sub (a b : LogExpr)
  | mul (a b : LogExpr)
  | div (a b : LogExpr)
  | sin (a : LogExpr)
  | log (a : LogExpr)
  deriving DecidableEq

namespace LogExpr

def raw : LogExpr → Expr
  | nat n => .nat n
  | var => .var
  | add a b => .add a.raw b.raw
  | sub a b => .sub a.raw b.raw
  | mul a b => .mul a.raw b.raw
  | div a b => .div a.raw b.raw
  | sin a => .sin a.raw
  | log a => .exp a.raw

def code (a : LogExpr) := a.raw.code

theorem code_injective : Function.Injective code := by
  have hinj : Function.Injective raw := by
    intro a
    induction a <;> intro b h <;> cases b <;> simp [raw] at h ⊢
    all_goals grind
  exact Expr.code_injective.comp hinj

def eval : LogExpr → ℝ → ℝ
  | nat n, _ => n
  | var, x => x
  | add a b, x => a.eval x + b.eval x
  | sub a b, x => a.eval x - b.eval x
  | mul a b, x => a.eval x * b.eval x
  | div a b, x => a.eval x / b.eval x
  | sin a, x => Real.sin (a.eval x)
  | log a, x => Real.log (a.eval x)

def Defined : LogExpr → ℝ → Prop
  | nat _, _ | var, _ => True
  | add a b, x | sub a b, x | mul a b, x => a.Defined x ∧ b.Defined x
  | div a b, x => a.Defined x ∧ b.Defined x ∧ b.eval x ≠ 0
  | sin a, x => a.Defined x
  | log a, x => a.Defined x ∧ 0 < a.eval x

def Everywhere (a : LogExpr) := ∀ x, a.Defined x

theorem analytic {a : LogExpr} {x : ℝ} (h : a.Defined x) : AnalyticAt ℝ a.eval x := by
  induction a with
  | nat k => exact analyticAt_const
  | var => exact analyticAt_id
  | add _ _ i j => exact (i h.1).add (j h.2)
  | sub _ _ i j => exact (i h.1).sub (j h.2)
  | mul _ _ i j => exact (i h.1).mul (j h.2)
  | div _ _ i j => exact (i h.1).div (j h.2.1) h.2.2
  | sin _ i => exact Real.analyticAt_sin.comp (i h)
  | log _ i => exact (i h.1).log h.2

def rat (q : QCode) : LogExpr :=
  .sub (.div (.nat q.1) (.nat (q.2.2+1))) (.div (.nat q.2.1) (.nat (q.2.2+1)))

theorem rat_code (q : QCode) : (rat q).code = (CompactTests.rat q).code := rfl

theorem rat_defined (q : QCode) : (rat q).Everywhere := by
  intro x
  simp [rat,Defined,eval]
  positivity

theorem rat_eval (q : QCode) (x : ℝ) : (rat q).eval x = val q :=
  CompactTests.rat_eval q x

end LogExpr

theorem Logarithmic.codes {F} (h : Logarithmic F) :
    ∃ a : ℕ → LogExpr, Primrec (fun e => (a e).code) ∧
      ∀ e, (a e).Everywhere ∧ (a e).eval = F e := by
  induction h with
  | const z =>
    refine ⟨fun _ => .sub (.nat z.toNat) (.nat (-z).toNat), .const _,fun e =>
      ⟨fun _ => ⟨trivial,trivial⟩,funext fun x => ?_⟩⟩
    have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
    push_cast at he
    exact he
  | param => exact ⟨LogExpr.nat,tag_pr 0,fun _ => ⟨fun _ => trivial,rfl⟩⟩
  | time => exact ⟨fun _ => .var,.const _,fun _ => ⟨fun _ => trivial,rfl⟩⟩
  | add _ _ i j =>
    obtain ⟨a,ha,ha'⟩ := i
    obtain ⟨b,hb,hb'⟩ := j
    exact ⟨fun e => .add (a e) (b e),(bin_pr 2).comp ha hb,fun e =>
      ⟨fun x => ⟨(ha' e).1 x,(hb' e).1 x⟩,funext fun x =>
        by simp [LogExpr.eval,(ha' e).2,(hb' e).2]⟩⟩
  | mul _ _ i j =>
    obtain ⟨a,ha,ha'⟩ := i
    obtain ⟨b,hb,hb'⟩ := j
    exact ⟨fun e => .mul (a e) (b e),(bin_pr 4).comp ha hb,fun e =>
      ⟨fun x => ⟨(ha' e).1 x,(hb' e).1 x⟩,funext fun x =>
        by simp [LogExpr.eval,(ha' e).2,(hb' e).2]⟩⟩
  | sin _ i =>
    obtain ⟨a,ha,ha'⟩ := i
    exact ⟨fun e => .sin (a e),(tag_pr 6).comp ha,fun e =>
      ⟨(ha' e).1, funext fun x => by simp [LogExpr.eval,(ha' e).2]⟩⟩
  | div _ _ h i j =>
    obtain ⟨a,ha,ha'⟩ := i
    obtain ⟨b,hb,hb'⟩ := j
    exact ⟨fun e => .div (a e) (b e),(bin_pr 5).comp ha hb,fun e =>
      ⟨fun x => ⟨(ha' e).1 x,(hb' e).1 x,by rw [(hb' e).2]; exact h e x⟩,funext fun x =>
        by simp [LogExpr.eval,(ha' e).2,(hb' e).2]⟩⟩
  | log _ h i =>
    obtain ⟨a,ha,ha'⟩ := i
    exact ⟨fun e => .log (a e),(tag_pr 7).comp ha,fun e =>
      ⟨fun x => ⟨(ha' e).1 x,by rw [(ha' e).2]; exact h e x⟩,funext fun x =>
        by simp [LogExpr.eval,(ha' e).2]⟩⟩

end Rates
