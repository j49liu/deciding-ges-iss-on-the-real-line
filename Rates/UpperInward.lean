import Rates.UpperTail
/-! The strict inward sign condition is a universal family of c.e.
conditions on compact intervals avoiding zero. -/

namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler Scalar.Tail.Search Set

namespace Upper

private def left (n : ℕ) : QCode := (1,0,n)
private def right (n : ℕ) : QCode := (n+1,0,0)
private def leftNeg (n : ℕ) : QCode := (0,n+1,0)
private def rightNeg (n : ℕ) : QCode := (0,1,n)

private theorem ends (n : ℕ) :
    val (left n) = 1 / (n+1:ℝ) ∧ val (right n) = (n+1:ℝ) ∧
    val (leftNeg n) = -(n+1:ℝ) ∧ val (rightNeg n) = -(1 / (n+1:ℝ)) := by
  simp [val,left,right,leftNeg,rightNeg,neg_div]

def intervals (c : CompactTest) (a n : ℕ) : Prop :=
  (∃ t, c.pass (bin 3 (Expr.nat 0).code a,left n,right n) t) ∧
  (∃ t, c.pass (a,leftNeg n,rightNeg n) t)

private theorem left_pr : Primrec left :=
  (Primrec.const 1).pair ((Primrec.const 0).pair .id)
private theorem right_pr : Primrec right :=
  Primrec.succ.pair (.const (0,0))
private theorem leftNeg_pr : Primrec leftNeg :=
  (Primrec.const 0).pair (Primrec.succ.pair (.const 0))
private theorem rightNeg_pr : Primrec rightNeg :=
  (Primrec.const 0).pair ((Primrec.const 1).pair .id)
private theorem pos_pr : Primrec fun y : ℕ × ℕ =>
    (bin 3 (Expr.nat 0).code y.1,left y.2,right y.2) :=
  ((bin_pr 3).comp (.const (Expr.nat 0).code) .fst).pair
    ((left_pr.comp .snd).pair (right_pr.comp .snd))
private theorem neg_pr : Primrec fun y : ℕ × ℕ => (y.1,leftNeg y.2,rightNeg y.2) :=
  Primrec.fst.pair ((leftNeg_pr.comp .snd).pair (rightNeg_pr.comp .snd))

theorem intervals_re (c : CompactTest) : Enumerable (intervals c) := by
  let P (x : ℕ × ℕ) (s : ℕ) := c.pass (bin 3 (Expr.nat 0).code x.1,left x.2,right x.2)
    s.unpair.1 ∧ c.pass (x.1,leftNeg x.2,rightNeg x.2) s.unpair.2
  have ht : PrimrecRel P :=
    (c.pr.comp (pos_pr.comp .fst) (Primrec.fst.comp (Primrec.unpair.comp .snd))).and
      (c.pr.comp (neg_pr.comp .fst) (Primrec.snd.comp (Primrec.unpair.comp .snd)))
  refine (exists_re (P := P) (PrimrecPred.computablePred ht)).of_eq ?_
  intro x
  constructor
  · rintro ⟨s,hs,hk⟩
    exact ⟨⟨_,hs⟩,_,hk⟩
  · rintro ⟨⟨t,ht⟩,s,hs⟩
    exact ⟨Nat.pair t s,by simpa only [P,Nat.unpair_pair] using And.intro ht hs⟩

private theorem covers {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, 1 / (n+1:ℝ) ≤ x ∧ x ≤ (n+1:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max x (1/x))
  have hh := (le_max_right x (1/x)).trans hn
  rw [div_le_iff₀ hx] at hh
  exact ⟨n,(div_le_iff₀ (by positivity)).mpr (by linarith),by linarith [(le_max_left _ _).trans hn]⟩

theorem inward_iff (c : CompactTest) (a : Expr) (ha : a.Everywhere) :
    Inward a.eval ↔ ∀ n, intervals c a.code n := by
  have ht (n : ℕ) : intervals c a.code n ↔
      (∀ x ∈ Icc (1 / (n+1:ℝ)) (n+1:ℝ), a.eval x < 0) ∧
      (∀ x ∈ Icc (-(n+1:ℝ)) (-(1 / (n+1:ℝ))), 0 < a.eval x) := by
    obtain ⟨hl,hr,hl',hr'⟩ := ends n
    have hh : 1 / (n+1:ℝ) ≤ (n+1:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h₁ := c.spec (.sub (.nat 0) a) (fun x => ⟨trivial,ha x⟩)
      (left n) (right n) (by rwa [hl,hr])
    have h₂ := c.spec a ha (leftNeg n) (rightNeg n)
      (by rw [hl',hr']; exact neg_le_neg hh)
    rw [hl,hr] at h₁
    rw [hl',hr'] at h₂
    simpa [intervals,Expr.eval] using! and_congr h₁ h₂
  simp only [ht]
  constructor
  · intro h n
    have ht : 0 < 1 / (n+1:ℝ) := by positivity
    constructor
    · intro x hx
      exact neg_of_mul_neg_right (h x (ht.trans_le hx.1).ne') (ht.trans_le hx.1).le
    · intro x hx
      have hx' := hx.2.trans_lt (neg_neg_of_pos ht)
      exact pos_of_mul_neg_right (h x hx'.ne) hx'.le
  · intro h x hx
    rcases hx.lt_or_gt with hneg|hpos
    · obtain ⟨n,h₁,h₂⟩ := covers (neg_pos.mpr hneg)
      exact mul_neg_of_neg_of_pos hneg ((h n).2 x ⟨by linarith,by linarith⟩)
    · obtain ⟨n,h₁,h₂⟩ := covers hpos
      exact mul_neg_of_pos_of_neg hpos ((h n).1 x ⟨h₁,h₂⟩)

end Upper
end Rates
