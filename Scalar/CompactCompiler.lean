import Scalar.CompactWindow

/-!
# Uniform computation of compact test queries

A fold over the input expression compiles a program for substitution.
The argument supplied to that program depends on the interval endpoints.
-/

namespace Scalar
open Nat
open Nat.Partrec (Code)

namespace Expr.Compiler
open Nat.Partrec.Code

private def substProgram : Ops Code :=
  let wrap (i : ℕ) := Code.pair (Code.const i)
  ⟨fun n => Code.const (Expr.nat n).code, Code.id,
    fun a b => wrap 2 (a.pair b), fun a b => wrap 3 (a.pair b),
    fun a b => wrap 4 (a.pair b), fun a b => wrap 5 (a.pair b),
    wrap 6, wrap 7⟩

private theorem subst_effective : substProgram.Effective := by
  have h (i : ℕ) : Primrec (Code.pair (Code.const i)) :=
    primrec₂_pair.comp (.const _) .id
  exact ⟨primrec_const.comp (tag_pr 0),
    (h 2).comp₂ primrec₂_pair, (h 3).comp₂ primrec₂_pair,
    (h 4).comp₂ primrec₂_pair, (h 5).comp₂ primrec₂_pair, h 6, h 7⟩

def substitutePartial (s x : ℕ) : Part ℕ := (substProgram.run s).eval x

theorem substitutePartial_partrec : Partrec₂ substitutePartial :=
  (eval_part.comp ((Ops.run_primrec subst_effective).comp .fst).to_comp .snd).to₂

theorem substitutePartial_code (a b : Expr) :
    substitutePartial a.code b.code = Part.some (a.substitute b).code := by
  rw [substitutePartial, Ops.run_code]
  unfold substitute
  induction a <;> simp_all [fold, substProgram, Nat.Partrec.Code.eval, Seq.seq, code]

end Expr.Compiler

namespace Window
open Expr.Compiler

private def ratioCode (p q : ℕ) := bin 5 (pair 0 p) (pair 0 (q+1))
private theorem ratio_pr : Primrec₂ ratioCode :=
  ((bin_pr 5).comp ((tag_pr 0).comp .fst) ((tag_pr 0).comp (Primrec.succ.comp .snd))).to₂

private def argumentCode (d m u v : ℕ) :=
  let s := (Expr.sin .var).code
  let l := ratioCode 1 m
  let r := ratioCode (u+1) v
  let y := bin 2 l (bin 4 (bin 3 r l) (bin 4 s s))
  if d = 0 then y else bin 3 (Expr.nat 0).code y

private theorem argument_code (d m u v : ℕ) :
    argumentCode d m u v = (argument d m u v).code := by
  by_cases h : d = 0 <;> simp only [argumentCode, argument, h, ite_true, ite_false] <;> rfl

private def literalCode (a k m u v : ℕ) :=
  if Ordered m u v then
    if k = 0 then bin 4 a a
    else if k = 1 then bin 3 (Expr.nat 0).code (bin 4 Expr.var.code a)
    else bin 4 Expr.var.code a
  else (Expr.nat 1).code

private theorem literal_code (a : Expr) (k m u v : ℕ) :
    literalCode a.code k m u v = (literal a k m u v).code := by
  unfold literal literalCode
  split_ifs <;> rfl

def detectCode (a : ℕ) :=
  bin 4 a (bin 2 (Expr.mul .var .var).code (Expr.substituteCode (.nat 0) a))

theorem detect_pr : Primrec detectCode :=
  (bin_pr 4).comp .id ((bin_pr 2).comp (.const _) (Expr.substituteCode_primrec (.nat 0)))

theorem detect_code (a : Expr) : detectCode a.code = (detect a).code := by
  rw [detectCode, Expr.substituteCode_spec]
  rfl

private def input (x : CompactQuery) : ℕ × ℕ :=
  let (a,k,d,m,u,v) := x
  (literalCode a k m u v, argumentCode d m u v)

private theorem input_pr : Primrec input := by
  have a : Primrec (fun x : CompactQuery => x.1) := .fst
  have k : Primrec (fun x : CompactQuery => x.2.1) := Primrec.fst.comp .snd
  have d : Primrec (fun x : CompactQuery => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have t : Primrec (fun x : CompactQuery => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have m := Primrec.fst.comp t
  have u := Primrec.fst.comp (Primrec.snd.comp t)
  have v := Primrec.snd.comp (Primrec.snd.comp t)
  have hl := ratio_pr.comp (.const 1) m
  have hr := ratio_pr.comp (Primrec.succ.comp u) v
  have hy := (bin_pr 2).comp hl ((bin_pr 4).comp ((bin_pr 3).comp hr hl)
    (.const (bin 4 (Expr.sin .var).code (Expr.sin .var).code)))
  have harg := Primrec.ite (Primrec.eq.comp d (.const 0)) hy
    ((bin_pr 3).comp (.const (Expr.nat 0).code) hy)
  have horder : PrimrecPred (fun x : CompactQuery =>
      Ordered x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
    Primrec.nat_le.comp (Primrec.succ.comp v)
      (Primrec.nat_mul.comp (Primrec.succ.comp u) (Primrec.succ.comp m))
  have hh := (bin_pr 4).comp (.const Expr.var.code) a
  have hlit := Primrec.ite horder
    (Primrec.ite (Primrec.eq.comp k (.const 0)) ((bin_pr 4).comp a a)
      (Primrec.ite (Primrec.eq.comp k (.const 1)) ((bin_pr 3).comp (.const (Expr.nat 0).code) hh)
        hh)) (.const (Expr.nat 1).code)
  exact hlit.pair harg

/-- A program for the single scalar formula used in each compact test. -/
def compile (x : CompactQuery) : Part ℕ :=
  (substitutePartial (input x).1 (input x).2).map detectCode

theorem compile_partrec : Partrec compile :=
  (substitutePartial_partrec.comp (Primrec.fst.comp input_pr).to_comp
    (Primrec.snd.comp input_pr).to_comp).map (detect_pr.comp .snd).to₂.to_comp

theorem compile_code (a : Expr) (k d m u v : ℕ) :
    compile (a.code,k,d,m,u,v) =
      Part.some (detect (amplitude a k d m u v)).code := by
  simp only [compile, input, argument_code, literal_code, substitutePartial_code,
    Part.map_some, detect_code, amplitude]

end Window
end Scalar
