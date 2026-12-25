import Rates.Tail
import Rates.Compact
import Rates.Hierarchy
import Scalar.RecurrenceSearch
import Scalar.AnalyticEval

/-! A failure of a closed tail or sector inequality is visible at a
rational point. Strict sign tests at rational arguments enumerate all such
failures, including violations at the endpoint of a tail. -/

namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler Scalar.Tail.Search

namespace Upper
variable {α : Type} [Primcodable α]

theorem pos_re {f : α → ℕ} {q : α → QCode} (hf : Primrec f) (hq : Primrec q) :
    REPred (fun x => ∃ n, signTests.pos (f x) (q x) n) :=
  exists_re (P := fun x n => signTests.pos (f x) (q x) n)
    (signTests.primPos.comp ((hf.comp .fst).pair ((hq.comp .fst).pair .snd))).computablePred

/-- Approximate x from the side pointing away from zero. -/
theorem rational_outward {p : ℝ → Prop} (ho : IsOpen {x | p x}) {x : ℝ} (hx : p x) :
    ∃ q : QCode, |x| < |val q| ∧ p (val q) := by
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp ho x hx
  rcases le_total 0 x with h|h
  · obtain ⟨q,hq,hq'⟩ := rational_between (show x < x+d by linarith)
    exact ⟨q,by rw [abs_of_nonneg h,abs_of_nonneg (h.trans hq.le)]; exact hq,
      hs (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)⟩
  · obtain ⟨q,hq,hq'⟩ := rational_between (show x-d < x by linarith)
    exact ⟨q,by rw [abs_of_nonpos h,abs_of_nonpos (hq'.le.trans h)]; linarith,
      hs (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)⟩

def diff (u v : ℕ) := bin 3 (bin 4 u u) (bin 4 v v)
theorem diff_pr : Primrec₂ diff := (bin_pr 3).comp
  ((bin_pr 4).comp .fst .fst) ((bin_pr 4).comp .snd .snd)

theorem diff_pos (a b : Expr) (ha : a.Everywhere) (hb : b.Everywhere) (q : QCode) :
    (∃ n, signTests.pos (diff a.code b.code) q n) ↔ |b.eval (val q)| < |a.eval (val q)| := by
  rw [show diff a.code b.code = (Expr.sub (.mul a a) (.mul b b)).code by rfl,signTests.pos_iff]
  simp [Expr.Defined,ha _,hb _,Expr.eval, ← sq,sub_pos,sq_lt_sq]

abbrev Triple := ℕ × ℕ × ℕ

def bad (z : Triple) (q : QCode) :=
  (∃ n, signTests.pos (diff Expr.var.code (Expr.nat z.2.2).code) q n) ∧
  (∃ n, signTests.pos (diff (Expr.nat z.2.1).code z.1) q n)

theorem bad_re : REPred (fun z : Triple => ∃ q, bad z q) := by
  have hR : Primrec (fun z : Triple × QCode => (Expr.nat z.1.2.2).code) :=
    (tag_pr 0).comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hM : Primrec (fun z : Triple × QCode => (Expr.nat z.1.2.1).code) :=
    (tag_pr 0).comp (Primrec.fst.comp (Primrec.snd.comp .fst))
  exact someP (P := bad) (both
    (pos_re (diff_pr.comp (.const Expr.var.code) hR) .snd)
    (pos_re (diff_pr.comp hM (Primrec.fst.comp .fst)) .snd))

theorem bad_iff (a : Expr) (ha : a.Everywhere) (M R : ℕ) (q : QCode) :
    bad (a.code,M,R) q ↔ (R:ℝ) < |val q| ∧ |a.eval (val q)| < M := by
  have h := diff_pos .var (.nat R) (fun _ => trivial) (fun _ => trivial) q
  have h' := diff_pos (.nat M) a (fun _ => trivial) ha q
  simpa [bad,Expr.eval] using and_congr h h'

def sectorCode (a n : ℕ) :=
  bin 2 (bin 4 Expr.var.code Expr.var.code)
    (bin 4 (bin 4 (Expr.nat (n+1)).code Expr.var.code) a)

theorem sector_pr : Primrec₂ sectorCode :=
  (bin_pr 2).comp (.const _) ((bin_pr 4).comp
    ((bin_pr 4).comp ((tag_pr 0).comp (Primrec.succ.comp .snd)) (.const _)) .fst)

theorem sector_iff (a : Expr) (ha : a.Everywhere) (hc : Continuous a.eval) (n : ℕ) :
    (¬ ∃ q t, signTests.pos (sectorCode a.code n) q t) ↔ Sector a.eval (n+1) := by
  let g : Expr := .add (.mul .var .var) (.mul (.mul (.nat (n+1)) .var) a)
  have h (q : QCode) : (∃ t, signTests.pos (sectorCode a.code n) q t) ↔
      0 < (val q)^2 + (n+1:ℝ) * val q * a.eval (val q) := by
    rw [show sectorCode a.code n = g.code by rfl,signTests.pos_iff]
    simp [g,Expr.Defined,ha _,Expr.eval,sq]
  constructor
  · intro hn x
    by_contra! ht
    have ho : IsOpen {y : ℝ | 0 < y^2 + (n+1:ℝ) * y * a.eval y} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨q,_,hq⟩ := rational_outward ho (x := x) (by linarith)
    exact hn ⟨q,(h q).mpr hq⟩
  · rintro hs ⟨q,hq⟩
    linarith [(h q).mp hq,hs (val q)]

end Upper
open Upper

theorem tail_counter : ∃ p : ℕ × ℕ × ℕ → Prop, REPred p ∧
    ∀ a : Scalar.Expr, a.Everywhere → Continuous a.eval → ∀ M R : ℕ,
      (¬ p (a.code,M,R)) ↔ ∀ x : ℝ, (R:ℝ) ≤ |x| → (M:ℝ) ≤ |a.eval x| := by
  refine ⟨_,bad_re,fun a ha hc M R => ?_⟩
  constructor
  · intro h x hx
    by_contra! hh
    have ho : IsOpen {y : ℝ | |a.eval y| < M} := isOpen_lt hc.abs continuous_const
    obtain ⟨q,hq,hh'⟩ := rational_outward ho hh
    exact h ⟨q,(bad_iff a ha M R q).mpr ⟨hx.trans_lt hq,hh'⟩⟩
  · rintro h ⟨q,hq⟩
    obtain ⟨hl,hu⟩ := (bad_iff a ha M R q).mp hq
    exact hu.not_ge (h _ hl.le)

theorem upper_linear : ∃ p, Scalar.SigmaTwo p ∧ ∀ a : Scalar.Expr,
    a.Everywhere → Continuous a.eval → (p a.code ↔ ∃ c : ℝ, 0 < c ∧ Sector a.eval c) := by
  let P (x : ℕ × ℕ) (q : QCode) := ∃ t, signTests.pos (sectorCode x.1 x.2) q t
  have hp : REPred (fun x : ℕ × ℕ => ∃ q, P x q) :=
    someP (P := P) (pos_re (sector_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)) .snd)
  refine ⟨fun z => ∃ n : ℕ, ¬ ∃ q, P (z,n) q,⟨fun z n => ∃ q, P (z,n) q,hp,fun _ => Iff.rfl⟩,?_⟩
  intro a ha hc
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n+1,by positivity,(sector_iff a ha hc n).mp hn⟩
  · rintro ⟨c,hc₀,hs⟩
    obtain ⟨n,hn⟩ := exists_nat_ge c
    refine ⟨n,(sector_iff a ha hc n).mpr ?_⟩
    intro x
    have ht : 0 ≤ -(x * a.eval x) := by
      apply nonneg_of_mul_nonneg_left _ hc₀
      linarith [hs x,sq_nonneg x]
    linarith [hs x,mul_nonneg (show 0 ≤ (n:ℝ)+1-c by linarith) ht]

end Rates
