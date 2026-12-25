import Scalar.CompactGrid
/-! Rational substitutions from Scalar.CompactDecision in the first companion.
Only the grid and interval parametrization are needed here. -/

namespace Scalar.CompactTests
open Scalar.Numeric Scalar.Window Set

def rat (l : QCode) : Expr := .sub (ratio l.1 l.2.2) (ratio l.2.1 l.2.2)

theorem rat_eval (l : QCode) (x : ℝ) : (rat l).eval x = val l := by
  rw [rat, Expr.eval, ratio_eval, ratio_eval, ← sub_div]
  rfl

def arg (l r : QCode) : Expr :=
  let s := Expr.sin .var
  .add (rat l) (.mul (.sub (rat r) (rat l)) (.mul s s))

theorem arg_eval (l r : QCode) (x : ℝ) :
    (arg l r).eval x = path (val l) (val r) x := by
  simp only [arg,Expr.eval,rat_eval,path]

theorem arg_defined (l r : QCode) (x : ℝ) : (arg l r).Defined x := by
  have h (q : QCode) : (rat q).Defined x := ⟨ratio_defined _ _ _,ratio_defined _ _ _⟩
  exact ⟨h l,⟨⟨h r,h l⟩,⟨trivial,trivial⟩⟩⟩

theorem arg_mem {l r : QCode} (h : val l ≤ val r) (x : ℝ) :
    (arg l r).eval x ∈ Icc (val l) (val r) := by
  rw [arg_eval,← path_range h]
  exact mem_range_self _

theorem covered {l r : QCode} {x : ℝ} (hx : x ∈ Icc (val l) (val r)) :
    ∃ t ∈ Icc (0:ℝ) 2, (arg l r).eval t = x := by
  have h0 : path (val l) (val r) 0 = val l := by simp [path]
  have hπ : path (val l) (val r) (Real.pi/2) = val r := by simp [path]
  have hc : Continuous (path (val l) (val r)) := by unfold path; fun_prop
  have hx' : x ∈ Icc (path (val l) (val r) 0) (path (val l) (val r) (Real.pi/2)) := by rwa [h0,hπ]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by positivity) hc.continuousOn hx'
  exact ⟨t,⟨ht.1,ht.2.trans (by linarith [Real.pi_lt_four])⟩,by rw [arg_eval, he]⟩

end Scalar.CompactTests
