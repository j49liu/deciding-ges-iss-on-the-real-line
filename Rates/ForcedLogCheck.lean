import Rates.ForcedLogGrid
import Rates.CheckChains

/-!
# Checking the exponential estimate for logarithmic fields

The rational chains and strict violation test are those of Rates.CheckChains.
Here the sign of each edge is tested by the logarithmic grid algorithm.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler Set Real Relation
open Classical

namespace LogCheck
open Check (Arg query query_pr side Steps Input Witness)

structure Test where
  pass : Query → ℕ → Prop
  pr : PrimrecRel pass
  spec : ∀ a : LogExpr, a.Everywhere → ∀ l r : QCode, val l ≤ val r →
    ((∃ n, pass (a.code,l,r) n) ↔ ∀ x ∈ Icc (val l) (val r), 0 < a.eval x)

variable (T : Test)

def check (z : Arg) (n : ℕ) :=
  ltQ z.2.1.1 z.2.2.1 ∧ ltQ z.2.1.2 z.2.2.2 ∧ T.pass (query z) n

theorem check_pr : PrimrecRel (check T) := by
  have hp : Primrec fun z : Arg × ℕ => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hq : Primrec fun z : Arg × ℕ => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  exact (ltQ_pr.comp (Primrec.fst.comp hp) (Primrec.fst.comp hq)).and
    ((ltQ_pr.comp (Primrec.snd.comp hp) (Primrec.snd.comp hq)).and
      (T.pr.comp (query_pr.comp .fst) .snd))


theorem check_iff {a : LogExpr} (ha : a.Everywhere) (s : ℕ) (p q : Node) :
    (∃ n, check T ((a.code,s),p,q) n) ↔ Edge (side s a.eval) p q := by
  simp only [check,Edge,exists_and_left,ltQ_iff]
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  let w := LogExpr.rat (subQ q.1 p.1)
  let d := LogExpr.rat (subQ q.2 p.2)
  by_cases h : s = 0
  · let e := w.add (d.mul a)
    have he : e.Everywhere := fun x => ⟨LogExpr.rat_defined _ _,LogExpr.rat_defined _ _,ha x⟩
    have eq : query ((a.code,s),p,q) = (e.code,p.1,q.1) := by subst s; rfl
    rw [eq,T.spec _ he _ _ hp.le]
    simp only [side,h,ite_true,e,d,w,LogExpr.eval,LogExpr.rat_eval,sub_val]
    exact forall_congr' fun x => forall_congr' fun _ => by constructor <;> intro hh <;> linarith
  · let e := w.sub (d.mul a)
    have he : e.Everywhere := fun x => ⟨LogExpr.rat_defined _ _,LogExpr.rat_defined _ _,ha x⟩
    have eq : query ((a.code,s),p,q) = (e.code,negQ q.1,negQ p.1) := by
      simp only [query,h,ite_false]; rfl
    rw [eq,T.spec _ he _ _ (by simp [hp.le])]
    simp only [side,h,ite_false,e,d,w,LogExpr.eval,LogExpr.rat_eval,sub_val,neg_val,reflectField,neg_neg]
    constructor
    · intro h x hx
      simpa using sub_pos.mp (h (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
    · intro h x hx
      simpa using sub_pos.mpr (h (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩)



def run (z : ℕ × ℕ) (v : Node × Bool) (l : Steps) : Node × Bool :=
  l.foldl (fun p q => (q.1,p.2 && decide (check T (z,p.1,q.1) q.2))) v

theorem run_pr : Primrec fun r : (ℕ × ℕ) × Node × Steps => run T r.1 (r.2.1,true) r.2.2 := by
  let A := (ℕ × ℕ) × Node × Steps
  let B := (Node × Bool) × Node × ℕ
  have z : Primrec fun r : A × B => r.1.1 := Primrec.fst.comp .fst
  have p : Primrec fun r : A × B => r.2.1 := Primrec.fst.comp .snd
  have q : Primrec fun r : A × B => r.2.2 := Primrec.snd.comp .snd
  have d := (check_pr T).comp (z.pair ((Primrec.fst.comp p).pair
    (Primrec.fst.comp q))) (Primrec.snd.comp q)
  have hd : Primrec fun r : A × B => decide (check T (r.1.1,r.2.1.1,r.2.2.1) r.2.2.2) :=
    d.decide
  refine Primrec.list_foldl (f := fun r : A => r.2.2) (g := fun r : A => (r.2.1,true))
    (h := fun a (b : B) => (b.2.1,b.1.2 && decide (check T (a.1,b.1.1,b.2.1) b.2.2)))
    (Primrec.snd.comp .snd) ((Primrec.fst.comp .snd).pair (.const true)) ?_
  exact ((Primrec.fst.comp q).pair (Primrec.and.comp (Primrec.snd.comp p) hd)).to₂


theorem run_iff {a : LogExpr} (ha : a.Everywhere) (s : ℕ) (p q : Node) :
    (∃ l, run T (a.code,s) (p,true) l = (q,true)) ↔
      ReflTransGen (Edge (side s a.eval)) p q := by
  constructor
  · rintro ⟨l,hl⟩
    suffices ∀ b : Bool, run T (a.code,s) (p,b) l = (q,true) →
        b = true ∧ ReflTransGen (Edge (side s a.eval)) p q from (this true hl).2
    clear hl
    induction l generalizing p with
    | nil =>
      intro b hb
      change (p,b) = (q,true) at hb
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
      exact ⟨rfl,.refl⟩
    | cons u l ih =>
      intro b hb
      obtain ⟨hh,hq⟩ := ih u.1 (b && decide (check T ((a.code,s),p,u.1) u.2)) hb
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      exact ⟨hh.1,hq.head ((check_iff T ha _ _ _).mp ⟨_,hh.2⟩)⟩
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | @tail y z _ h ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨n,hn⟩ := (check_iff T ha s y z).mpr h
      refine ⟨l ++ [(z,n)],?_⟩
      unfold run at hl ⊢
      rw [List.foldl_append,hl]
      simp [hn]

def success (z : Input × Witness) :=
  run T (z.1.1,z.2.1) (z.2.2.1,true) z.2.2.2.2.1 = (z.2.2.2.1,true)

variable (V : QCode → QCode → Node → Node → ℕ → Prop)

def bad (z : Input) (w : Witness) :=
  ltQ (natQ 0) w.2.1.1 ∧ ltQ (natQ 0) w.2.2.1.1 ∧
    success T (z,w) ∧ V z.2.1 z.2.2 w.2.1 w.2.2.1 w.2.2.2.2

private theorem success_pr : PrimrecPred (success T) := by
  have a : Primrec fun z : Input × Witness => z.1.1 := Primrec.fst.comp .fst
  have s : Primrec fun z : Input × Witness => z.2.1 := Primrec.fst.comp .snd
  have p : Primrec fun z : Input × Witness => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have q : Primrec fun z : Input × Witness => z.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have r : Primrec fun z : Input × Witness => z.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have hm : Primrec fun z : Input × Witness =>
      ((z.1.1,z.2.1),z.2.2.1,z.2.2.2.2.1) :=
    (a.pair s).pair (p.pair (Primrec.fst.comp r))
  have hh := (run_pr T).comp hm
  have ht : Primrec (fun z : Input × Witness => (z.2.2.2.1,true)) := q.pair (.const true)
  exact Primrec.eq.comp hh ht

theorem bad_pr (hv : PrimrecPred fun z : Input × Witness =>
    V z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2) : PrimrecRel (bad T V) := by
  have p : Primrec fun z : Input × Witness => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have q : Primrec fun z : Input × Witness => z.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  have he := success_pr T
  exact (ltQ_pr.comp (.const (natQ 0)) (Primrec.fst.comp p)).and
    ((ltQ_pr.comp (.const (natQ 0)) (Primrec.fst.comp q)).and (he.and
      hv))

theorem bad_iff (hV : ∀ K c : QCode, ∀ p q : Node, 0 < val K → 0 < val p.1 → 0 < val q.1 →
    ((∃ n, V K c p q n) ↔ ¬ val c * (val q.2-val p.2) ≤ log (val q.1/val p.1) + log (val K)))
    (a : LogExpr) (ha : a.Everywhere) (hf : LocallyLipschitz a.eval) (h0 : a.eval 0 = 0)
    (K c : QCode) (hK : 1 ≤ val K) (hc : 0 < val c) :
    (¬ ∃ w, bad T V (a.code,K,c) w) ↔ Estimate a.eval (val K) (val c) := by
  have hk := zero_lt_one.trans_le hK
  rw [estimate_iff_chains hf h0 hK hc]
  constructor
  · intro hn
    suffices ∀ s, ChainBound (side s a.eval) (val K) (val c) from ⟨this 0,this 1⟩
    intro s p q hp h
    have hq : 0 < val q.1 := by
      clear hn
      induction h with
      | refl => exact hp
      | tail _ hh ih => exact ih.trans hh.1
    by_contra hb
    obtain ⟨n,hv⟩ := (hV K c p q hk hp hq).mpr hb
    obtain ⟨l,hl⟩ := (run_iff T ha s p q).mpr h
    exact hn ⟨(s,p,q,l,n), (ltQ_iff _ _).mpr (by simpa), (ltQ_iff _ _).mpr (by simpa), hl, hv⟩
  · rintro ⟨h1,h2⟩ ⟨⟨s,p,q,l,n⟩,hp,hq,hl,hv⟩
    have he : ChainBound (side s a.eval) (val K) (val c) := by
      unfold side; split <;> assumption
    have hp' : 0 < val p.1 := by simpa using (ltQ_iff _ _).mp hp
    have hq' : 0 < val q.1 := by simpa using (ltQ_iff _ _).mp hq
    exact (hV K c p q hk hp' hq').mp ⟨n,hv⟩
      (he p q hp' ((run_iff T ha s p q).mp ⟨l,hl⟩))

end LogCheck

theorem log_estimate_counter :
    ∃ P : ℕ × QCode × QCode → Prop, REPred P ∧ ∀ a : LogExpr,
      a.Everywhere → LocallyLipschitz a.eval → a.eval 0 = 0 →
      ∀ K c : QCode, 1 ≤ val K → 0 < val c →
      ((¬ P (a.code,K,c)) ↔ Estimate a.eval (val K) (val c)) := by
  let T : LogCheck.Test := ⟨LogGrid.pass,LogGrid.pass_pr,LogGrid.spec⟩
  exact ⟨_,exists_pr_re (LogCheck.bad_pr T _ (Check.rejects_pr signTests)),
    LogCheck.bad_iff T _ (Check.violation_iff signTests)⟩

end Rates
