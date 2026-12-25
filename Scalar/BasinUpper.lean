import Scalar.Phase
import Scalar.Syntax
import Scalar.Hierarchy

/-!
# Compact tests and arithmetical upper bounds

This file isolates the uses of the compact test of Lemma 3.3 in Theorems
6.1 and 8.3. Only enumerable rejection of compact conditions is needed.
Invalid expressions need not yield an answer.
-/

namespace Scalar

open Set Real
open scoped ContDiff

/-- Projection of an enumerable predicate along one natural coordinate. -/
theorem project_enumerable {α : Type} [Primcodable α] {P : α → ℕ → Prop}
    (h : REPred (fun a : α × ℕ => P a.1 a.2)) : REPred fun x => ∃ n, P x n := by
  obtain ⟨b,hb,he⟩ := bounded_matrix h
  let T (x : α) (m : ℕ) := Machine.BoundedTrace (b (x,m.unpair.1)) m.unpair.2
  have ht : PrimrecRel T := Machine.boundedTrace_primrecRel.comp
    (hb.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd)))
    ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd)
  apply (exists_re (P := T) (PrimrecPred.computablePred ht)).of_eq
  intro x
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m.unpair.1, (he _).mpr (Machine.boundedTrace_sound hm)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (Machine.predicate_iff_exists_bound _).mp ((he (x,n)).mp hn)
    exact ⟨Nat.pair n k, by simpa [T] using hk⟩

/-- A zero side code selects the positive half-line. -/
def sidePoint (d : ℕ) (x : ℝ) : ℝ := if d = 0 then x else -x

/-- Compact tests for nonvanishing, inward sign and outward sign. -/
def signTest (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  if k = 0 then f x ≠ 0 else if k = 1 then x*f x < 0 else 0 < x*f x

/-- Arguments encode the formula, test, side, and three natural endpoint
parameters. The interval is empty when its lower endpoint exceeds its upper. -/
abbrev CompactQuery := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Rejection must be enumerable uniformly in the finite query. The point
tested is either t or -t, so the intervals never touch the origin. -/
def CompactFailures : Prop :=
  ∃ bad : CompactQuery → Prop, REPred bad ∧
    ∀ a : Expr, a.Valid → ∀ k d m u v : ℕ,
      ¬bad (a.code, k, d, m, u, v) ↔
        ∀ t ∈ Icc (1 / ((m:ℝ)+1)) (((u:ℝ)+1) / ((v:ℝ)+1)),
          signTest k a.field (sidePoint d t)

namespace CompactFailures

variable {bad : CompactQuery → Prop} {a : Expr}

/-- The union of compact intervals with lower endpoints tending to zero,
on a single fixed side. -/
private theorem ray (hb : ∀ k d m u v : ℕ,
    ¬bad (a.code, k, d, m, u, v) ↔
      ∀ t ∈ Icc (1 / ((m:ℝ)+1)) (((u:ℝ)+1) / ((v:ℝ)+1)),
        signTest k a.field (sidePoint d t)) (k d u v : ℕ) :
    (¬∃ m, bad (a.code, k, d, m, u, v)) ↔
      ∀ t : ℝ, 0 < t → t ≤ ((u:ℝ)+1) / ((v:ℝ)+1) → signTest k a.field (sidePoint d t) := by
  constructor
  · intro h t ht htu
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
    exact (hb k d m u v).mp (fun he => h ⟨m, he⟩) t ⟨hm.le, htu⟩
  · rintro h ⟨m, hm⟩
    exact (hb k d m u v).mpr
      (fun t ht => h t (lt_of_lt_of_le (by positivity) ht.1) ht.2) hm

private theorem sides (P : ℝ → Prop) (r : ℝ) :
    (∀ d : ℕ, ∀ t : ℝ, 0 < t → t ≤ r → P (sidePoint d t)) ↔
      ∀ x : ℝ, x ≠ 0 → |x| ≤ r → P x := by
  constructor
  · intro h x hx hx'
    rcases lt_or_gt_of_ne hx with hn | hp
    · simpa [sidePoint] using h 1 (-x) (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at hx')
    · exact h 0 x hp (by rwa [abs_of_pos hp] at hx')
  · intro h d t ht htr
    apply h
    · simp [sidePoint]; split <;> simp [ht.ne']
    · simp [sidePoint]; split <;> simpa [abs_of_pos ht]

private theorem local_iff (P : ℝ → Prop) :
    (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ 0 → |x| < r → P x) ↔
      ∃ n : ℕ, ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 / ((n:ℝ)+1) → P x := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨n, fun x hx hxr => h x hx (hxr.trans_lt hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, by positivity, fun x hx hxr => hn x hx hxr.le⟩

private theorem unstable_iff {f : ℝ → ℝ} (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    ¬LS f ↔ ∃ d n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 / ((n:ℝ)+1) →
      0 < sidePoint d t * f (sidePoint d t) := by
  rw [ls_iff hf h0]
  constructor
  · intro h
    rw [not_forall] at h
    obtain ⟨r, hr⟩ := h
    rw [Classical.not_imp] at hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr.1
    rcases not_and_or.mp hr.2 with hl | hr'
    · refine ⟨1, n, fun t ht htn => ?_⟩
      have hft : f (-t) < 0 := lt_of_not_ge fun h =>
        hl ⟨-t, neg_lt_neg (htn.trans_lt hn), neg_neg_of_pos ht, h⟩
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hft
    · refine ⟨0, n, fun t ht htn => ?_⟩
      exact mul_pos ht (lt_of_not_ge fun h => hr' ⟨t, ht, htn.trans_lt hn, h⟩)
  · rintro ⟨d, n, h⟩ hls
    obtain ⟨⟨x, hr, hx, hfx⟩, ⟨y, hy, hty, hfy⟩⟩ :=
      hls (1 / ((n:ℝ)+1)) (by positivity)
    by_cases hd : d = 0
    · have hw := h y hy hty.le
      simp only [sidePoint, hd, ite_true] at hw
      exact hw.not_ge (mul_nonpos_of_nonneg_of_nonpos hy.le hfy)
    · have hw := h (-x) (neg_pos.mpr hx) (by linarith)
      simp only [sidePoint, hd, ite_false, neg_neg] at hw
      exact hw.not_ge (mul_nonpos_of_nonpos_of_nonneg hx.le hfx)

/-- The innermost quantifier over the lower cutoff can be absorbed in
an enumeration, uniformly in all other finite parameters. -/
private theorem ray_re {α : Type} [Primcodable α] (hb : REPred bad)
    {e k d u v : α → ℕ} (he : Primrec e) (hk : Primrec k)
    (hd : Primrec d) (hu : Primrec u) (hv : Primrec v) :
    REPred fun x => ∃ m, bad (e x, k x, d x, m, u x, v x) := by
  apply project_enumerable
  exact Partrec.comp hb
    (((he.comp Primrec.fst).pair ((hk.comp Primrec.fst).pair ((hd.comp Primrec.fst).pair
      (Primrec.snd.pair ((hu.comp Primrec.fst).pair (hv.comp Primrec.fst)))))).to_comp)

private theorem local_upper (h : CompactFailures) (k : ℕ) :
    ∃ p : ℕ → Prop, SigmaTwo p ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ 0 → |x| < r → signTest k a.field x) := by
  obtain ⟨bad, hb, hv⟩ := h
  let R (e n : ℕ) := ∃ d m, bad (e,k,d,m,0,n)
  have hR : Enumerable R := by
    unfold Enumerable R
    apply project_enumerable
    exact ray_re hb (Primrec.fst.comp Primrec.fst) (Primrec.const k)
      Primrec.snd (Primrec.const 0) (Primrec.snd.comp Primrec.fst)
  refine ⟨fun e => ∃ n, ¬R e n, ⟨R, hR, fun _ => Iff.rfl⟩, ?_⟩
  intro a ha
  rw [local_iff]
  apply exists_congr
  intro n
  rw [← sides]
  unfold R
  rw [not_exists]
  apply forall_congr'
  intro d
  simpa only [Nat.cast_zero, zero_add] using ray (hv a ha) k d 0 n

theorem isolation (h : CompactFailures) :
    ∃ p : ℕ → Prop, SigmaTwo p ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ Isolated a.field) :=
  h.local_upper 0

theorem las (h : CompactFailures) :
    ∃ p : ℕ → Prop, SigmaTwo p ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ LAS a.field) := by
  obtain ⟨p, hp, hiff⟩ := h.local_upper 1
  refine ⟨p, hp, fun a ha => ?_⟩
  rw [las_iff (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz a.field_zero]
  exact hiff a ha

theorem ls (h : CompactFailures) :
    ∃ p : ℕ → Prop, PiTwo p ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ LS a.field) := by
  obtain ⟨bad, hb, hv⟩ := h
  let R (e n : ℕ) := ∃ m, bad (e,2,n.unpair.1,m,0,n.unpair.2)
  have hR : Enumerable R :=
    ray_re hb Primrec.fst (Primrec.const 2)
      ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd)
      (Primrec.const 0) ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd)
  refine ⟨fun e => ¬∃ n, ¬R e n, ⟨R, hR, fun _ => not_not⟩, ?_⟩
  intro a ha
  have hu := unstable_iff (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz a.field_zero
  apply not_iff_not.mp
  rw [not_not, hu]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n.unpair.1, n.unpair.2, ?_⟩
    simpa [signTest] using
      (ray (hv a ha) 2 n.unpair.1 0 n.unpair.2).mp hn
  · rintro ⟨d, n, hn⟩
    refine ⟨Nat.pair d n, ?_⟩
    simp only [R, Nat.unpair_pair]
    apply (ray (hv a ha) 2 d 0 n).mpr
    simpa [signTest] using hn

theorem gas (h : CompactFailures) :
    ∃ p : ℕ → Prop, REPred (fun e => ¬p e) ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ GAS a.field) := by
  obtain ⟨bad, hb, hv⟩ := h
  let R (e : ℕ) := ∃ u d m, bad (e,1,d,m,u,0)
  have hR : REPred R := by
    unfold R
    apply project_enumerable
    apply project_enumerable
    exact ray_re hb (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
      Primrec.snd (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
  refine ⟨fun e => ¬ R e, hR.of_eq (fun _ => not_not.symm), ?_⟩
  intro a ha
  rw [gas_iff (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz a.field_zero]
  constructor
  · intro hr x hx
    obtain ⟨u, hu⟩ := exists_nat_gt |x|
    have hw : ∀ d : ℕ, ∀ t : ℝ, 0 < t → t ≤ ((u:ℝ)+1) / ((0:ℕ)+1:ℝ) →
        signTest 1 a.field (sidePoint d t) :=
      fun d => (ray (hv a ha) 1 d u 0).mp (fun hm => hr ⟨u, d, hm⟩)
    exact (sides _ _).mp hw x hx (by norm_num; linarith)
  · rintro hs ⟨u, d, hm⟩
    apply (ray (hv a ha) 1 d u 0).mpr _ hm
    exact (sides _ _).mpr (fun y hy _ => hs y hy) d

/-- Nonmembership of 1/2 has an enumerable set of codes on the entire
valid class, without a stability or boundedness promise. -/
theorem half (h : CompactFailures) :
    ∃ p : ℕ → Prop, REPred (fun e => ¬p e) ∧ ∀ a : Expr, a.Valid →
      (p a.code ↔ (1/2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨bad, hb, hv⟩ := h
  have hR : REPred fun e => ∃ m, bad (e,1,0,m,0,1) :=
    ray_re hb Primrec.id (Primrec.const 1) (Primrec.const 0) (Primrec.const 0) (Primrec.const 1)
  refine ⟨fun e => ¬ ∃ m, bad (e,1,0,m,0,1), hR.of_eq (fun _ => not_not.symm), ?_⟩
  intro a ha
  have hr := ray (hv a ha) 1 0 0 1
  simp only [Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two] at hr
  rw [mem_basin_iff_pos (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
    a.field_zero (by norm_num)]
  apply hr.trans
  constructor
  · intro h t ht htu
    exact neg_of_mul_neg_right (h t ht htu) ht.le
  · intro h t ht htu
    exact mul_neg_of_pos_of_neg ht (h t ht htu)

/-- On the full promise, nonmembership is uniformly enumerable in the
expression and arbitrary nonzero rational initial state. -/
theorem rational (h : CompactFailures) :
    ∃ b : (ℕ × ℕ × ℕ × ℕ) → Prop, REPred b ∧
      ∀ a : Expr, a.Valid → ∀ d u v : ℕ, ¬b (a.code, d, u, v) ↔
        sidePoint d (((u:ℝ)+1) / ((v:ℝ)+1)) ∈ Basin a.field := by
  obtain ⟨bad, hb, hv⟩ := h
  let b (x : ℕ × ℕ × ℕ × ℕ) := ∃ m, bad (x.1, 1, x.2.1, m, x.2.2.1, x.2.2.2)
  have hR : REPred b :=
    ray_re hb Primrec.fst (Primrec.const 1) (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine ⟨b, hR, ?_⟩
  intro a ha d u v
  apply (ray (hv a ha) 1 d u v).trans
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hq : 0 < ((u:ℝ)+1) / ((v:ℝ)+1) := by positivity
  by_cases hd : d = 0
  · simp only [sidePoint, hd, ite_true, mem_basin_iff_pos hf a.field_zero hq]
    constructor
    · intro h t ht htu
      exact neg_of_mul_neg_right (h t ht htu) ht.le
    · intro h t ht htu
      exact mul_neg_of_pos_of_neg ht (h t ht htu)
  · simp only [sidePoint, hd, ite_false, mem_basin_iff_neg hf a.field_zero (neg_neg_of_pos hq)]
    constructor
    · intro h t htu ht
      have hx : - -t * a.field (- -t) < 0 := h (-t) (neg_pos.mpr ht) (by linarith)
      simp only [neg_neg] at hx
      exact pos_of_mul_neg_right hx ht.le
    · intro h t ht htu
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (h _ (neg_le_neg htu) (neg_neg_of_pos ht))

end CompactFailures
end Scalar
