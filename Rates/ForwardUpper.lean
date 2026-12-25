import Rates.ForwardTime
import Rates.CheckChains
import Scalar.RecurrenceSearch

/-! A Π₂ upper bound for forward completeness from every initial condition. -/
namespace Rates
open Scalar Scalar.Numeric Scalar.Tail.Search Scalar.Expr.Compiler Relation
namespace Forward

private def test (P : Check.Arg → Prop) (s : ℕ) (x : ℕ × ℕ) (y : Node × Node) :=
  ltQ (natQ x.2) y.1.1 ∧ ltQ (natQ x.2) (subQ y.2.2 y.1.2) ∧
  P ((bin 3 (Expr.nat 0).code x.1,s),y)

private theorem test_re {P : Check.Arg → Prop} (hP : REPred P) (s : ℕ) :
    REPred (fun x => ∃ y, test P s x y) := by
  have ha : Primrec fun z : (ℕ × ℕ) × Node × Node => z.1.1 := Primrec.fst.comp .fst
  have hn : Primrec fun z : (ℕ × ℕ) × Node × Node => natQ z.1.2 :=
    natQ_pr.comp (Primrec.snd.comp .fst)
  have hp : Primrec fun z : (ℕ × ℕ) × Node × Node => z.2.1 := Primrec.fst.comp .snd
  have hq : Primrec fun z : (ℕ × ℕ) × Node × Node => z.2.2 := Primrec.snd.comp .snd
  have ht := ltQ_pr.comp hn (subQ_pr.comp (Primrec.snd.comp hq) (Primrec.snd.comp hp))
  have hu := ltQ_pr.comp hn (Primrec.fst.comp hp)
  have hv : Primrec fun z : (ℕ × ℕ) × Node × Node =>
      ((bin 3 (Expr.nat 0).code z.1.1,s),z.2) :=
    (((bin_pr 3).comp (.const _) ha).pair (.const s)).pair .snd
  exact someP (P := test P s) (both hu.computablePred.to_re
    (both ht.computablePred.to_re (pre hP hv)))

theorem criterion :
    ∃ R : ℕ → ℕ → Prop, Enumerable R ∧
      ∀ a : Expr, a.Everywhere → LocallyLipschitz a.eval →
        ((∀ n, R a.code n) ↔ ForwardComplete a.eval) := by
  obtain ⟨P,hP,h⟩ := Check.reach_re
  refine ⟨fun z n => (∃ y, test P 0 (z,n) y) ∧ ∃ y, test P 1 (z,n) y,
    both (test_re hP 0) (test_re hP 1),?_⟩
  intro a ha hf
  let g : Expr := .sub (.nat 0) a
  have hg : g.Everywhere := fun x => ⟨trivial,ha x⟩
  have he : g.eval = -a.eval := by funext x; simp [g,Expr.eval]
  have ht (s : ℕ) :
      (∀ n, ∃ y, test P s (a.code,n) y) ↔ Delays (Check.side s a.eval) := by
    have he' : Check.side s g.eval = -Check.side s a.eval := by
      rw [he]; unfold Check.side; split <;> rfl
    have hr := h g hg s
    rw [he'] at hr
    change (∀ n : ℕ, ∃ y : Node × Node, ltQ (natQ n) y.1.1 ∧
      ltQ (natQ n) (subQ y.2.2 y.1.2) ∧ P ((g.code,s),y)) ↔ _
    simp [Prod.exists,ltQ_iff,sub_val,hr,Delays]
  rw [forall_and,ht 0,ht 1,iff_delays hf]
  simp [Check.side]

end Forward

theorem upper_forward : ∃ p, Scalar.PiTwo p ∧
    ∀ a : Scalar.Expr, a.Everywhere → LocallyLipschitz a.eval →
      (p a.code ↔ ForwardComplete a.eval) := by
  obtain ⟨R,hR,h⟩ := Forward.criterion
  exact ⟨fun z => ∀ n, R z n,⟨R,hR,fun _ => not_forall⟩,h⟩

end Rates
