import Rates.CompactArgs
import Scalar.Hierarchy

/-! # Semideciding strict positivity on compact intervals
Only the grid half of the compact-interval machinery is used. -/
namespace Rates
open Scalar Scalar.Numeric Scalar.Window Scalar.Expr.Compiler Scalar.CompactTests Set
theorem rational_between {x y : ℝ} (h : x < y) : ∃ q : QCode, x < val q ∧ val q < y := by
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn h
  let q := (a.num.toNat,(-a.num).toNat,a.den-1)
  have hq : val q = (a:ℝ) := by
    have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg a.num)
    push_cast at he
    rw [Rat.cast_def]
    simp only [val,q,he,Nat.cast_pred a.den_pos,sub_add_cancel]
  exact ⟨q,hq.symm ▸ ha,hq.symm ▸ hb⟩

theorem rat_pr : Primrec fun q => (rat q).code := by
  have a : Primrec (fun q : QCode => q.1) := .fst
  have b : Primrec (fun q : QCode => q.2.1) := Primrec.fst.comp .snd
  have d : Primrec (fun q : QCode => (Expr.nat (q.2.2+1)).code) :=
    (tag_pr 0).comp (Primrec.succ.comp (Primrec.snd.comp .snd))
  exact (bin_pr 3).comp ((bin_pr 5).comp ((tag_pr 0).comp a) d)
    ((bin_pr 5).comp ((tag_pr 0).comp b) d)


theorem rat_defined (q : QCode) : (rat q).Everywhere :=
  fun _ => ⟨ratio_defined _ _ _,ratio_defined _ _ _⟩

abbrev Query := ℕ × QCode × QCode

def compile (p : Query) :=
  substitutePartial p.1 (arg p.2.1 p.2.2).code

theorem compile_partrec : Partrec compile := by
  have l : Primrec (fun p : Query => p.2.1) := Primrec.fst.comp .snd
  have r : Primrec (fun p : Query => p.2.2) := Primrec.snd.comp .snd
  have ht := (bin_pr 2).comp (rat_pr.comp l)
    ((bin_pr 4).comp ((bin_pr 3).comp (rat_pr.comp r) (rat_pr.comp l))
      (.const (Expr.mul (.sin .var) (.sin .var)).code))
  exact substitutePartial_partrec.comp .fst ht.to_comp

set_option backward.isDefEq.respectTransparency.types false in
theorem compact_re :
    ∃ P : Query → Prop, REPred P ∧ ∀ (g : Expr), g.Everywhere →
      ∀ l r : QCode, val l ≤ val r → (P (g.code,l,r) ↔ ∀ x ∈ Icc (val l) (val r), 0 < g.eval x) := by
  classical
  let search (a : ℕ) := Nat.rfind fun n => Part.some (decide (Grid.Pass a n))
  have hs : Partrec search := Partrec.rfind (PrimrecPred.computablePred Grid.pass_pr).decide.partrec
  have hp : Partrec fun x => (compile x).bind search := compile_partrec.bind (hs.comp Computable.snd).to₂
  refine ⟨_,hp.dom_re,fun g hg l r hl => ?_⟩
  change ((substitutePartial g.code (arg l r).code).bind search).Dom ↔ _
  rw [substitutePartial_code,Part.bind_some]
  unfold search
  refine Nat.rfind_dom.trans ?_
  simp only [Part.mem_some_iff,decide_eq_true_eq,Part.some_dom,implies_true,and_true,eq_comm (a := true)]
  constructor
  · rintro ⟨n,hp⟩ x hx
    obtain ⟨t,ht,rfl⟩ := covered hx
    simpa only [Expr.eval_substitute] using Grid.sound hp t ht
  · intro h
    refine Grid.complete (fun x => Expr.defined_substitute (arg_defined _ _ _) (hg _)) ?_
    exact fun x _ => by rw [Expr.eval_substitute]; exact h _ (arg_mem hl x)

structure CompactTest where
  pass : Query → ℕ → Prop
  pr : PrimrecRel pass
  spec : ∀ (g : Expr), g.Everywhere → ∀ l r : QCode, val l ≤ val r →
    ((∃ n, pass (g.code,l,r) n) ↔ ∀ x ∈ Icc (val l) (val r), 0 < g.eval x)

theorem has_compact : Nonempty CompactTest := by
  obtain ⟨P,hP,h⟩ := compact_re
  obtain ⟨b,hb,hb'⟩ := bounded_matrix hP
  refine ⟨fun p n => Machine.BoundedTrace (b p) n,
    Machine.boundedTrace_primrecRel.comp (hb.comp .fst) .snd, fun g hg l r hl => ?_⟩
  rw [← Machine.predicate_iff_exists_bound,← hb',h _ hg l r hl]

end Rates
