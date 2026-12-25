import Scalar.Compact
import Scalar.AnalyticEval

/-!
# Effective isolation of a simple zero

Rational balls carry separate precision parameters for derivative
enclosures and endpoint evaluations. Every simple zero admits arbitrarily
fine certificates. The same balls enclose auxiliary expressions regular
only near the specified zero.
-/

namespace Scalar.Bracket

open Set Filter Numeric
open scoped Topology

abbrev Data := QCode × QCode × ℕ × ℕ
def box (p : Data) : Box := (p.1,p.2.1,true)
def left (p : Data) := subQ p.1 p.2.1
def right (p : Data) := addQ p.1 p.2.1
def slope (g : ℕ) (p : Data) := enclose (Expr.Compiler.diffCode g) (box p) p.2.2.1
def Valid (g : ℕ) (p : Data) :=
  ltQ (natQ 0) p.2.1 ∧
  (((slope g p).pos ∧ (sample g (left p) p.2.2.2).negSign ∧
     (sample g (right p) p.2.2.2).pos) ∨
    ((slope g p).negSign ∧ (sample g (left p) p.2.2.2).pos ∧
     (sample g (right p) p.2.2.2).negSign))

theorem valid_pr : PrimrecRel Valid := by
  change PrimrecPred (fun p : ℕ × Data => Valid p.1 p.2)
  unfold Valid
  have hp : Primrec (fun p : ℕ × Data => p.2) := .snd
  have hc := Primrec.fst.comp hp
  have hr := Primrec.fst.comp (Primrec.snd.comp hp)
  have ht := Primrec.snd.comp (Primrec.snd.comp hp)
  have hs : Primrec (fun p : ℕ × Data => slope p.1 p.2) :=
    (enclose_pr.comp ((Expr.Compiler.diffCode_pr.comp .fst).pair
      ((hc.pair (hr.pair (.const true))).pair (Primrec.fst.comp ht)))).of_eq (fun _ => rfl)
  have hl : Primrec (fun p : ℕ × Data => sample p.1 (left p.2) p.2.2.2.2) :=
    (sample_pr.comp (Primrec.fst.pair
    ((subQ_pr.comp hc hr).pair (Primrec.snd.comp ht)))).of_eq (fun _ => rfl)
  have hu : Primrec (fun p : ℕ × Data => sample p.1 (right p.2) p.2.2.2.2) :=
    (sample_pr.comp (Primrec.fst.pair
    ((addQ_pr.comp hc hr).pair (Primrec.snd.comp ht)))).of_eq (fun _ => rfl)
  exact (ltQ_pr.comp (.const (natQ 0)) hr).and
    (((Box.pos_pr.comp hs).and ((Box.negSign_pr.comp hl).and (Box.pos_pr.comp hu))).or
      ((Box.negSign_pr.comp hs).and ((Box.pos_pr.comp hl).and (Box.negSign_pr.comp hu))))

variable {g : Expr} {p : Data} {x : ℝ}

theorem contains_iff : (box p).Contains x ↔ x ∈ Icc (val (left p)) (val (right p)) := by
  simp only [Box.Contains, box, left, right, sub_val, add_val, mem_Icc, abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

private theorem continuous (hg : g.Everywhere) : Continuous g.eval :=
  continuous_iff_continuousAt.mpr fun x => (Expr.analyticAt_eval (hg x)).continuousAt

private theorem pos (hg : g.Everywhere) (h : (slope g.code p).pos)
    (hx : x ∈ Icc (val (left p)) (val (right p))) : 0 < deriv g.eval x := by
  rw [hg.derivative]
  rw [slope, Expr.Compiler.diffCode_spec] at h
  exact (enclosure_sound g.diff (n := p.2.2.1) (contains_iff.mpr hx) h.1).2.positive h

private theorem neg (hg : g.Everywhere) (h : (slope g.code p).negSign)
    (hx : x ∈ Icc (val (left p)) (val (right p))) : deriv g.eval x < 0 := by
  rw [hg.derivative]
  rw [slope, Expr.Compiler.diffCode_spec] at h
  exact (enclosure_sound g.diff (n := p.2.2.1) (contains_iff.mpr hx) h.1).2.negative h

theorem Valid.sound (h : Valid g.code p) (hg : g.Everywhere) :
    ∃ x, (box p).Contains x ∧ g.eval x = 0 ∧ deriv g.eval x ≠ 0 := by
  have hr := (ltQ_iff _ _).mp h.1
  simp only [nat_val,Nat.cast_zero] at hr
  have hl : val (left p) ≤ val (right p) := by simp only [left,right,sub_val,add_val]; linarith
  rcases h.2 with ⟨hs,hl',hr'⟩|⟨hs,hl',hr'⟩
  · have ha := (signTests.neg_iff g (left p)).mp ⟨_,hl'⟩
    have hb := (signTests.pos_iff g (right p)).mp ⟨_,hr'⟩
    obtain ⟨y,hy,hz⟩ := intermediate_value_Ioo hl (continuous hg).continuousOn
      (show (0:ℝ) ∈ Ioo _ _ from ⟨ha.2,hb.2⟩)
    exact ⟨y,contains_iff.mpr (Ioo_subset_Icc_self hy),hz,
      (pos hg hs (Ioo_subset_Icc_self hy)).ne'⟩
  · have ha := (signTests.pos_iff g (left p)).mp ⟨_,hl'⟩
    have hb := (signTests.neg_iff g (right p)).mp ⟨_,hr'⟩
    obtain ⟨y,hy,hz⟩ := intermediate_value_Ioo' hl (continuous hg).continuousOn
      (show (0:ℝ) ∈ Ioo _ _ from ⟨hb.2,ha.2⟩)
    exact ⟨y,contains_iff.mpr (Ioo_subset_Icc_self hy),hz,
      (neg hg hs (Ioo_subset_Icc_self hy)).ne⟩

private theorem centers (x : ℝ) :
    ∃ c : ℕ → QCode, ∀ n, x < val (c n) ∧ val (c n) < x + 1 / (n+1 : ℝ) := by
  have he (n : ℕ) : ∃ q : QCode, x < val q ∧ val q < x + 1 / (n+1 : ℝ) := by
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn
      (show x < x + 1 / (n+1 : ℝ) from lt_add_of_pos_right _ (by positivity))
    let q := (a.num.toNat,(-a.num).toNat,a.den-1)
    have hq : val q = (a:ℝ) := by
      have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg a.num)
      push_cast at he
      rw [Rat.cast_def]
      simp only [val,q,he,Nat.cast_pred a.den_pos,sub_add_cancel]
    exact ⟨q,hq.symm ▸ ha, hq.symm ▸ hb⟩
  exact Classical.axiomOfChoice he

theorem shrinking (x : ℝ) : ∃ p : ℕ → Data,
    Box.Converges (fun n => box (p n)) atTop x ∧
    ∀ n, (p n).2.2.1 = n ∧ x ∈ Ioo (val (left (p n))) (val (right (p n))) := by
  obtain ⟨c,hc⟩ := centers x
  let d (n : ℕ) : QCode := (1,0,n)
  let p (n : ℕ) : Data := (c n,d n,n,0)
  have hd (n : ℕ) : val (d n) = 1/((n:ℝ)+1) := by simp [d,val]
  have ht : Tendsto (fun n : ℕ => val (d n)) atTop (𝓝 0) := by
    simp only [hd]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨p,⟨?_,ht,.of_forall (fun _ => rfl)⟩,fun n => ⟨rfl,?_⟩⟩
  · have ht' := (tendsto_const_nhds (x := x)).add ht
    rw [add_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun n => (hc n).1.le) (fun n => by rw [hd]; exact (hc n).2.le)
  · simp only [left,right,sub_val,add_val,p,hd,mem_Ioo]
    obtain ⟨ha,hb⟩ := hc n
    constructor <;> linarith


def Good (g a : ℕ) (p : Data) :=
  Valid g p ∧ (enclose a (box p) p.2.2.1).pos

theorem good_pr : PrimrecPred (fun p : ℕ × ℕ × Data => Good p.1 p.2.1 p.2.2) := by
  have hp : Primrec (fun p : ℕ × ℕ × Data => p.2.2) := Primrec.snd.comp .snd
  have hc := Primrec.fst.comp hp
  have hr := Primrec.fst.comp (Primrec.snd.comp hp)
  have ht := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hp))
  have hs : Primrec (fun p : ℕ × ℕ × Data => enclose p.2.1 (box p.2.2) p.2.2.2.2.1) :=
    (enclose_pr.comp ((Primrec.fst.comp .snd).pair
      ((hc.pair (hr.pair (.const true))).pair ht))).of_eq fun _ => rfl
  exact (valid_pr.comp .fst hp).and (Box.pos_pr.comp hs)

theorem Good.sound {a : Expr} (h : Good g.code a.code p) (hg : g.Everywhere) :
    ∃ x, g.eval x = 0 ∧ deriv g.eval x ≠ 0 ∧ a.Defined x ∧ 0 < a.eval x := by
  obtain ⟨x,hx,hz,hd⟩ := h.1.sound hg
  obtain ⟨ha,hc⟩ := enclosure_sound a (n := p.2.2.1) hx h.2.1
  exact ⟨x,hz,hd,ha,hc.positive h.2⟩

theorem good_of_root {a : Expr} (hg : g.Everywhere)
    (hz : g.eval x = 0) (hd : deriv g.eval x ≠ 0)
    (ha : a.Defined x) (ha' : 0 < a.eval x) :
    ∃ p, Good g.code a.code p := by
  obtain ⟨p,hb,hp⟩ := shrinking x
  have ht : Tendsto (fun n => (p n).2.2.1) atTop atTop := by
    simp only [(hp _).1]
    exact tendsto_id
  have he := (enclosure_converges hb ht ha).positive ha'
  have hs := enclosure_converges hb ht (hg.diff x)
  rw [hg.derivative] at hd
  have hs' : ∀ᶠ n in atTop, (slope g.code (p n)).negSign ∨ (slope g.code (p n)).pos := by
    simp only [slope,Expr.Compiler.diffCode_spec]
    rcases hd.lt_or_gt with h|h
    · exact (hs.negative h).mono fun _ => Or.inl
    · exact (hs.positive h).mono fun _ => Or.inr
  obtain ⟨n,he',hs'⟩ := (he.and hs').exists
  let r := p n
  have hx : x ∈ Ioo (val (left r)) (val (right r)) := (hp n).2
  have hl := hx.1.trans hx.2
  have hv : ltQ (natQ 0) r.2.1 := by
    simp only [left,right,sub_val,add_val] at hl
    rw [ltQ_iff,nat_val,Nat.cast_zero]
    linarith
  have hx' := Ioo_subset_Icc_self hx
  let q (t : ℕ) : Data := (r.1,r.2.1,r.2.2.1,t)
  rcases hs' with h|h
  · have hm := strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous hg).continuousOn
      (fun _ hy => neg hg h (interior_subset hy))
    have hu := hm (left_mem_Icc.mpr hl.le) hx' hx.1
    have hw := hm hx' (right_mem_Icc.mpr hl.le) hx.2
    rw [hz] at hu hw
    obtain ⟨t,ht₁,ht₂⟩ := (((sample_converges (hg _)).positive hu).and
      ((sample_converges (hg _)).negative hw)).exists
    exact ⟨q t,⟨hv,Or.inr ⟨h,ht₁,ht₂⟩⟩,he'⟩
  · have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous hg).continuousOn
      (fun _ hy => pos hg h (interior_subset hy))
    have hu := hm (left_mem_Icc.mpr hl.le) hx' hx.1
    have hw := hm hx' (right_mem_Icc.mpr hl.le) hx.2
    rw [hz] at hu hw
    obtain ⟨t,ht₁,ht₂⟩ := (((sample_converges (hg _)).negative hu).and
      ((sample_converges (hg _)).positive hw)).exists
    exact ⟨q t,⟨hv,Or.inl ⟨h,ht₁,ht₂⟩⟩,he'⟩

end Scalar.Bracket
