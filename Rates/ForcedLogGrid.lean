import Rates.ForcedLogEval

/-!
# Compact positivity test for the logarithmic grammar

Use the sine parametrization of Scalar.CompactDecision. A grid cell
has two enclosures, one for its image in the requested interval and
one for the expression on that image. A certificate checks both.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Scalar.Grid Scalar.CompactTests Scalar.Expr.Compiler Set Filter
open scoped Topology

namespace LogGrid

def imageBox (E : ℕ × Box × ℕ → Box) (z : Query) (i n : ℕ) := E ((arg z.2.1 z.2.2).code, cell i n, n)

def gridTest (E L : ℕ × Box × ℕ → Box) (z : Query) (n : ℕ) :=
  ∀ i < width n, (imageBox E z i n).Valid ∧ (L (z.1,imageBox E z i n,n)).pos

private theorem bounded {α : Type} [Denumerable α] {P : ℕ → α → Prop}
    (hp : PrimrecRel P) {k : α → ℕ} (hk : Primrec k) :
    PrimrecPred (fun p : α => ∀ i < k p, P i p) := by
  have h : PrimrecRel (fun i n : ℕ => P i (Denumerable.ofNat α n)) :=
    hp.comp .fst ((Primrec.ofNat _).comp .snd)
  exact (h.forall_lt.comp hk Primrec.encode).of_eq (by simp)

theorem gridTest_pr {E L : ℕ × Box × ℕ → Box} (he : Primrec E) (hL : Primrec L) :
    PrimrecRel (gridTest E L) := by
  let D := ℕ × Query × ℕ
  have hz : Primrec (fun p : D => p.2.1) := Primrec.fst.comp .snd
  have hn : Primrec (fun p : D => p.2.2) := Primrec.snd.comp .snd
  have l := rat_pr.comp (Primrec.fst.comp (Primrec.snd.comp hz))
  have r := rat_pr.comp (Primrec.snd.comp (Primrec.snd.comp hz))
  have harg : Primrec (fun p : D => (arg p.2.1.2.1 p.2.1.2.2).code) :=
    (bin_pr 2).comp l ((bin_pr 4).comp ((bin_pr 3).comp r l)
      (.const (Expr.mul (.sin .var) (.sin .var)).code))
  have hc : Primrec (fun p : D => cell p.1 p.2.2) :=
    (Primrec.fst.pair ((Primrec.const 0).pair hn)).pair
      (((Primrec.const 1).pair ((Primrec.const 0).pair hn)).pair (.const true))
  have hb : Primrec (fun p : D => imageBox E p.2.1 p.1 p.2.2) := he.comp (harg.pair (hc.pair hn))
  have hf := hL.comp ((Primrec.fst.comp hz).pair (hb.pair hn))
  have hv : PrimrecPred Box.Valid := Primrec.eq.comp (Primrec.snd.comp .snd) (.const true)
  have ht : PrimrecRel (fun i (p : Query × ℕ) =>
      (imageBox E p.1 i p.2).Valid ∧ (L (p.1.1,imageBox E p.1 i p.2,p.2)).pos) :=
    (hv.comp hb).and (Box.pos_pr.comp hf)
  have hw : Primrec width := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) Primrec.succ)
  exact bounded ht (hw.comp .snd)

variable {E L : ℕ × Box × ℕ → Box}

theorem sound
    (hs : ∀ g : Expr, ∀ {t : ℝ} {b : Box} {n : ℕ}, b.Contains t →
      (E (g.code,b,n)).Valid → (E (g.code,b,n)).Contains (g.eval t))
    (hs' : ∀ a : LogExpr, ∀ {t : ℝ} {b : Box} {n : ℕ}, b.Contains t →
      (L (a.code,b,n)).Valid → (L (a.code,b,n)).Contains (a.eval t))
    {a : LogExpr} {l r : QCode} {n : ℕ} (h : gridTest E L (a.code,l,r) n) :
    ∀ x ∈ Icc (val l) (val r), 0 < a.eval x := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := covered hx
  obtain ⟨i,hi,hc⟩ := cover ht n
  obtain ⟨hb,hp⟩ := h i hi
  have hx' := hs (arg l r) (n := n) hc hb
  exact (hs' a (n := n) hx' hp.1).positive hp

theorem complete
    (he : ∀ {g : Expr} {x : ℝ} {b : ℕ → Box} {N : ℕ → ℕ}, Box.Converges b atTop x →
      Tendsto N atTop atTop → g.Defined x →
      Box.Converges (fun i => E (g.code,b i,N i)) atTop (g.eval x))
    (he' : ∀ {a : LogExpr} {x : ℝ} {b : ℕ → Box} {N : ℕ → ℕ}, Box.Converges b atTop x →
      Tendsto N atTop atTop → a.Defined x →
      Box.Converges (fun i => L (a.code,b i,N i)) atTop (a.eval x))
    {a : LogExpr} (ha : a.Everywhere) {l r : QCode} (hl : val l ≤ val r)
    (h : ∀ x ∈ Icc (val l) (val r), 0 < a.eval x) : ∃ n, gridTest E L (a.code,l,r) n := by
  by_contra! hn
  unfold gridTest at hn
  have hbad (n : ℕ) : ∃ i < width n, ¬ ((imageBox E (a.code,l,r) i n).Valid ∧
      (L (a.code,imageBox E (a.code,l,r) i n,n)).pos) := by
    by_contra! hc
    exact hn n hc
  choose i hi hfail using hbad
  have hx (n : ℕ) : val (cell (i n) n).1 ∈ Icc (0:ℝ) 2 := by
    rw [cell_center]
    have hb : i n ≤ 2 * (n+1) := Nat.le_of_lt_succ (hi n)
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hb)⟩
  obtain ⟨x,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  have hc : Box.Converges (fun j => cell (i (φ j)) (φ j)) atTop x := by
    refine ⟨ht,?_,.of_forall (fun _ => rfl)⟩
    simp only [cell_radius]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hb := he hc hφ.tendsto_atTop (arg_defined l r x)
  have hp := (he' hb hφ.tendsto_atTop (ha _)).positive (h _ (arg_mem hl x))
  obtain ⟨j,hj⟩ := (hb.good.and hp).exists
  exact hfail (φ j) hj

abbrev pass := gridTest (fun z => enclose z.1 z.2.1 z.2.2)
  (fun z => LogEval.encloseLog z.1 z.2.1 z.2.2)

theorem pass_pr : PrimrecRel pass := gridTest_pr enclose_pr LogEval.encloseLog_pr

theorem spec (a : LogExpr) (ha : a.Everywhere) (l r : QCode) (hl : val l ≤ val r) :
    (∃ n, pass (a.code,l,r) n) ↔ ∀ x ∈ Icc (val l) (val r), 0 < a.eval x :=
  ⟨fun ⟨_,h⟩ => sound (E := fun z => enclose z.1 z.2.1 z.2.2)
    (L := fun z => LogEval.encloseLog z.1 z.2.1 z.2.2)
    (fun g _ _ _ h1 h2 => (enclosure_sound g h1 h2).2)
    LogEval.sound h, complete enclosure_converges LogEval.converges ha hl⟩

end LogGrid

end Rates
