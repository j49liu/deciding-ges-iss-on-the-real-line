import Rates.Chains

/-! # Enumeration of failures of proposed exponential estimates -/
noncomputable section
namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler Scalar.CompactTests Set Real Relation
open Classical

theorem exists_pr_re {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    {R : α → β → Prop} (h : PrimrecRel R) : REPred (fun x => ∃ y, R x y) := by
  have hs := Scalar.exists_re (P := fun a n => R a ((Encodable.decode (α := β) n).getD default))
    (PrimrecPred.computablePred (h.comp .fst (Primrec.option_getD_default.comp (Primrec.decode.comp .snd))))
  exact hs.of_eq fun a => ⟨fun ⟨n,hn⟩ => ⟨_,hn⟩,
    fun ⟨y,hy⟩ => ⟨Encodable.encode y,by simpa⟩⟩

namespace Check
def side (s : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := if s = 0 then f else reflectField f

abbrev Arg := (ℕ × ℕ) × Node × Node
def query (z : Arg) : Query :=
  let f := z.1.1
  let p := z.2.1
  let q := z.2.2
  let w := (rat (subQ q.1 p.1)).code
  let d := (rat (subQ q.2 p.2)).code
  if z.1.2 = 0 then (bin 2 w (bin 4 d f),p.1,q.1)
  else (bin 3 w (bin 4 d f),negQ q.1,negQ p.1)

theorem query_pr : Primrec query := by
  have hf : Primrec fun z : Arg => z.1.1 := Primrec.fst.comp .fst
  have hp : Primrec fun z : Arg => z.2.1 := Primrec.fst.comp .snd
  have hq : Primrec fun z : Arg => z.2.2 := Primrec.snd.comp .snd
  have ha := Primrec.fst.comp hp
  have hb := Primrec.fst.comp hq
  have hw := rat_pr.comp (subQ_pr.comp hb ha)
  have hd := rat_pr.comp (subQ_pr.comp (Primrec.snd.comp hq) (Primrec.snd.comp hp))
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 0))
    (((bin_pr 2).comp hw ((bin_pr 4).comp hd hf)).pair (ha.pair hb))
    (((bin_pr 3).comp hw ((bin_pr 4).comp hd hf)).pair
      ((negQ_pr.comp hb).pair (negQ_pr.comp ha)))

variable (T : CompactTest)

def check (z : Arg) (n : ℕ) :=
  ltQ z.2.1.1 z.2.2.1 ∧ ltQ z.2.1.2 z.2.2.2 ∧ T.pass (query z) n

theorem check_pr : PrimrecRel (check T) := by
  have hp : Primrec fun z : Arg × ℕ => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have hq : Primrec fun z : Arg × ℕ => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  exact (ltQ_pr.comp (Primrec.fst.comp hp) (Primrec.fst.comp hq)).and
    ((ltQ_pr.comp (Primrec.snd.comp hp) (Primrec.snd.comp hq)).and
      (T.pr.comp (query_pr.comp .fst) .snd))


theorem check_iff {a : Expr} (ha : a.Everywhere) (s : ℕ) (p q : Node) :
    (∃ n, check T ((a.code,s),p,q) n) ↔ Edge (side s a.eval) p q := by
  simp only [check,Edge,exists_and_left,ltQ_iff]
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  let w := rat (subQ q.1 p.1)
  let d := rat (subQ q.2 p.2)
  by_cases h : s = 0
  · let e := w.add (d.mul a)
    have he : e.Everywhere := fun x => ⟨rat_defined _ _,rat_defined _ _,ha x⟩
    have eq : query ((a.code,s),p,q) = (e.code,p.1,q.1) := by subst s; rfl
    rw [eq,T.spec _ he _ _ hp.le]
    simp only [side,h,ite_true,e,d,w,Expr.eval,rat_eval,sub_val]
    exact forall_congr' fun x => forall_congr' fun _ => by constructor <;> intro hh <;> linarith
  · let e := w.sub (d.mul a)
    have he : e.Everywhere := fun x => ⟨rat_defined _ _,rat_defined _ _,ha x⟩
    have eq : query ((a.code,s),p,q) = (e.code,negQ q.1,negQ p.1) := by
      simp only [query,h,ite_false]; rfl
    rw [eq,T.spec _ he _ _ (by simp [hp.le])]
    simp only [side,h,ite_false,e,d,w,Expr.eval,rat_eval,sub_val,neg_val,reflectField,neg_neg]
    constructor
    · intro h x hx
      simpa using sub_pos.mp (h (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩)
    · intro h x hx
      simpa using sub_pos.mpr (h (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩)

abbrev Steps := List (Node × ℕ)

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


theorem run_iff {a : Expr} (ha : a.Everywhere) (s : ℕ) (p q : Node) :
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

def violation (K c : QCode) (p q : Node) : Expr :=
  let t := mulQ (negQ c) (subQ q.2 p.2)
  (rat p.1).sub (((rat K).mul (rat t).exp).mul (rat q.1))

def vCode (K c : QCode) (p q : Node) := (violation K c p q).code

variable (S : SignTests)

def rejects (K c : QCode) (p q : Node) (n : ℕ) :=
  S.pos (vCode K c p q) (natQ 0) n

theorem violation_iff (K c : QCode) (p q : Node) (hK : 0 < val K)
    (hp : 0 < val p.1) (hq : 0 < val q.1) :
    (∃ n, rejects S K c p q n) ↔
    ¬ val c * (val q.2-val p.2) ≤ log (val q.1/val p.1) + log (val K) := by
  have hd : (violation K c p q).Everywhere :=
    fun x => ⟨rat_defined _ _,⟨rat_defined _ _,rat_defined _ _⟩,rat_defined _ _⟩
  unfold rejects vCode
  rw [S.pos_iff,and_iff_right (hd _),time_bound_iff hK hq hp]
  simp only [violation,Expr.eval,rat_eval,mul_val,neg_val,sub_val,not_le,sub_pos]


theorem reach_re : ∃ P : Arg → Prop, REPred P ∧ ∀ a : Expr, a.Everywhere →
    ∀ s p q, P ((a.code,s),p,q) ↔ ReflTransGen (Edge (side s a.eval)) p q := by
  obtain ⟨T⟩ := has_compact
  let R (z : Arg) (l : Steps) := run T z.1 (z.2.1,true) l = (z.2.2,true)
  have hp : Primrec (fun z : Arg × Steps => z.1.2) := Primrec.snd.comp .fst
  have hm : Primrec fun z : Arg × Steps => (z.1.1,z.1.2.1,z.2) :=
    (Primrec.fst.comp .fst).pair ((Primrec.fst.comp hp).pair .snd)
  have hh := (run_pr T).comp hm
  have ht : Primrec fun z : Arg × Steps => (z.1.2.2,true) :=
    (Primrec.snd.comp hp).pair (.const true)
  have hr : PrimrecRel R := Primrec.eq.comp hh ht
  exact ⟨_,exists_pr_re hr,fun _ ha => run_iff T ha⟩

abbrev Input := ℕ × QCode × QCode
abbrev Witness := ℕ × Node × Node × Steps × ℕ

def success (z : Input × Witness) :=
  run T (z.1.1,z.2.1) (z.2.2.1,true) z.2.2.2.2.1 = (z.2.2.2.1,true)

variable (V : QCode → QCode → Node → Node → ℕ → Prop)

def bad (z : Input) (w : Witness) :=
  ltQ (natQ 0) w.2.1.1 ∧ ltQ (natQ 0) w.2.2.1.1 ∧
    success T (z,w) ∧ V z.2.1 z.2.2 w.2.1 w.2.2.1 w.2.2.2.2

private theorem violation_pr : Primrec (fun z : Input × Witness =>
      (violation z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1).code) := by
  have a : Primrec fun z : Input × Witness => z.1.1 := Primrec.fst.comp .fst
  have kc : Primrec fun z : Input × Witness => z.1.2 := Primrec.snd.comp .fst
  have s : Primrec fun z : Input × Witness => z.2.1 := Primrec.fst.comp .snd
  have t : Primrec fun z : Input × Witness => z.2.2 := Primrec.snd.comp .snd
  have p := Primrec.fst.comp t
  have q := Primrec.fst.comp (Primrec.snd.comp t)
  have r := Primrec.snd.comp (Primrec.snd.comp t)
  have d := mulQ_pr.comp (negQ_pr.comp (Primrec.snd.comp kc))
    (subQ_pr.comp (Primrec.snd.comp q) (Primrec.snd.comp p))
  have v : Primrec (fun z : Input × Witness =>
      (violation z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1).code) := (bin_pr 3).comp (rat_pr.comp (Primrec.fst.comp p))
    ((bin_pr 4).comp ((bin_pr 4).comp (rat_pr.comp (Primrec.fst.comp kc))
      ((tag_pr 7).comp (rat_pr.comp d))) (rat_pr.comp (Primrec.fst.comp q)))
  exact v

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
    (a : Expr) (ha : a.Everywhere) (hf : LocallyLipschitz a.eval) (h0 : a.eval 0 = 0)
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

theorem rejects_pr_aux (v : QCode → QCode → Node → Node → ℕ)
    (hv : Primrec fun z : Input × Witness => v z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1) :
    PrimrecPred fun z : Input × Witness =>
      S.pos (v z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1) (natQ 0) z.2.2.2.2.2 := by
  have r : Primrec fun z : Input × Witness => z.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact S.primPos.comp (hv.pair ((Primrec.const (natQ 0)).pair (Primrec.snd.comp r)))

theorem rejects_pr : PrimrecPred fun z : Input × Witness =>
    rejects S z.1.2.1 z.1.2.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2 :=
  rejects_pr_aux S vCode violation_pr
end Check

theorem estimate_counter :
    ∃ P : ℕ × QCode × QCode → Prop, REPred P ∧ ∀ a : Expr,
      a.Everywhere → LocallyLipschitz a.eval → a.eval 0 = 0 →
      ∀ K c : QCode, 1 ≤ val K → 0 < val c →
      ((¬ P (a.code,K,c)) ↔ Estimate a.eval (val K) (val c)) := by
  obtain ⟨T⟩ := has_compact
  exact ⟨_,exists_pr_re (Check.bad_pr T _ (Check.rejects_pr signTests)),
    Check.bad_iff T _ (Check.violation_iff signTests)⟩

end Rates
