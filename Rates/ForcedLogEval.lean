import Rates.ForcedLogSyntax
import Rates.ForcedLogBall

/-!
# Enclosing a logarithmic expression

The uniform fold and rational ball operations come from
Scalar.AnalyticEval. The last unary operation uses exponential
comparisons to enclose the logarithm.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Filter

namespace LogEval

def operations (p : Box × ℕ) : Expr.Ops Box :=
  { ops p with exp := fun b => LogBall.log b p.2 }

def encloseLog (a : ℕ) (x : Box) (n : ℕ) := (operations (x,n)).run a

theorem operations_pr : Expr.Ops.Uniform operations := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := ops_pr
  exact ⟨h1,h2,h3,h4,h5,h6,h7,LogBall.log_pr.comp₂ .right (Primrec.snd.comp₂ .left)⟩

theorem encloseLog_pr : Primrec (fun p : ℕ × Box × ℕ => encloseLog p.1 p.2.1 p.2.2) :=
  (Expr.Ops.uniform_run operations_pr).comp .snd .fst

theorem sound (a : LogExpr) {x : ℝ} {q : Box} {n : ℕ}
    (hx : q.Contains x) (hv : (encloseLog a.code q n).Valid) :
    (encloseLog a.code q n).Contains (a.eval x) := by
  simp only [encloseLog, LogExpr.code, Expr.Ops.run_code] at hv ⊢
  induction a with
  | nat k =>
    simpa [LogExpr.raw, Expr.fold, LogExpr.eval, operations, ops] using Box.pt_contains (natQ k)
  | var => exact hx
  | add a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hv
    exact (ia ha).add (ib hb)
  | sub a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hv
    rw [LogExpr.eval,sub_eq_add_neg]
    exact (ia ha).add (ib hb).neg
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hv
    exact (ia ha).mul (ib hb)
  | div a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hv
    have hbi : (Box.inv (b.raw.fold (operations (q,n)))).Valid := hb
    rw [LogExpr.eval,div_eq_mul_inv]
    exact (ia ha).mul ((ib ((Bool.and_eq_true _ _).mp hbi).1).inv hbi).2
  | sin a ia => exact (ia ((Bool.and_eq_true _ _).mp hv).1).sin (n := n) hv
  | log a ia =>
    have h := LogBall.log_sound (b := a.raw.fold (operations (q,n))) (n := n) hv
    exact (h.2 _ (LogBall.contains_norm (ia h.1))).2

theorem converges {α : Type} {l : Filter α} {a : LogExpr} {x : ℝ}
    {q : α → Box} {N : α → ℕ} (hx : Box.Converges q l x)
    (hn : Tendsto N l atTop) (ha : a.Defined x) :
    Box.Converges (fun i => encloseLog a.code (q i) (N i)) l (a.eval x) := by
  simp only [encloseLog, LogExpr.code, Expr.Ops.run_code]
  induction a with
  | nat k =>
    simpa [LogExpr.raw, Expr.fold, LogExpr.eval, operations, ops] using
      (Box.const_converges (l := l) (natQ k))
  | var => exact hx
  | add a b ia ib => exact (ia ha.1).add (ib ha.2)
  | sub a b ia ib =>
    rw [LogExpr.eval,sub_eq_add_neg]
    exact (ia ha.1).add (ib ha.2).neg
  | mul a b ia ib => exact (ia ha.1).mul (ib ha.2)
  | div a b ia ib =>
    rw [LogExpr.eval,div_eq_mul_inv]
    exact (ia ha.1).mul ((ib ha.2.1).inv ha.2.2)
  | sin a ia => exact (ia ha).sin hn
  | log a ia => exact LogBall.log_converges (ia ha.1) hn ha.2

end LogEval

end Rates
