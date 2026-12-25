import Rates.ForcedPolygon

/-!
# Correctness of the finite evaluation algorithm

For a positive rational with denominator D, the small-input ramps
starting at index D are saturated. Their geometric sum is exact.
The numerator bounds the number of nonzero large-input ramps.
-/

noncomputable section
namespace Rates
open Scalar.Numeric

variable {B : ℕ → ℕ} {d : ℕ → QCode} {f : ℝ → ℝ} {q : QCode}

namespace GainPolygon

theorem sat_val (q : QCode) : val (satQ q) = sat (val q) := by
  unfold satQ
  split
  · rename_i h
    simp [ltQ_iff] at h
    rw [sat_zero h.le]
    simp
  · rename_i h
    split
    · rename_i h'
      simp [ltQ_iff] at h'
      rw [sat_one h'.le]
      simp
    · rename_i h'
      simp [ltQ_iff] at h h'
      rw [sat, max_eq_right h, min_eq_right h']

theorem val_upper (q : QCode) : val q ≤ q.1 := by
  rw [val, div_le_iff₀ (by positivity)]
  nlinarith [show (0:ℝ) ≤ q.1 * (q.2.2 : ℝ) by positivity]

theorem val_lower (hq : 0 < val q) : 1 / (2:ℝ)^(q.2.2+1) ≤ val q := by
  have h : q.2.1+1 ≤ q.1 := by
    rw [val, lt_div_iff₀ (by positivity), zero_mul, sub_pos] at hq
    exact_mod_cast hq
  have hp : (q.2.2:ℝ)+1 ≤ 2^(q.2.2+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q.2.2+1)).le
  apply (one_div_le_one_div_of_le (by positivity) hp).trans
  rw [val]
  exact div_le_div_of_nonneg_right (by linarith [show (q.2.1:ℝ)+1 ≤ q.1 by exact_mod_cast h])
    (by positivity)

private theorem small_tail (hd : GainData f B d) (hq : 0 < val q) :
    ∑' i : ℕ, small B d (i + (q.2.2+1)) (val q) = 2 * weight B (q.2.2+1) := by
  let n := q.2.2+1
  have hs (i : ℕ) : small B d (i+n) (val q) = weight B n * ((2:ℝ)⁻¹)^i := by
    have hdle : val (d (i+n+1)) ≤ val q := by
      apply (hd _).2.1.trans
      apply le_trans _ (val_lower hq)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (show n ≤ i+n+1 by omega))
    rw [small, sat_one ((one_le_div (hd _).1).mpr hdle), mul_one, weight, weight, pow_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  change (∑' i : ℕ, small B d (i+n) (val q)) = 2 * weight B n
  simp only [hs]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

def data (q : QCode) (d : ℕ → QCode) (B : ℕ → ℕ) : Data :=
  (q, (List.range (q.2.2+3)).map d, (List.range (2*q.1+6)).map B)

private theorem getB {i : ℕ} (hi : i < 2*q.1+6) : bAt (data q d B) i = B i := by
  simp [bAt, data, List.getElem?_range hi]

private theorem getD {i : ℕ} (hi : i < q.2.2+3) : dAt (data q d B) i = d i := by
  simp [dAt, data, List.getElem?_range hi]

theorem weight_val (i : ℕ) : val (weightQ (data q d B) i) = weight B i := by
  simp [weightQ, getB (i := 2) (q := q) (by omega), weight, div_eq_mul_inv]

theorem small_val (i : ℕ) (hi : i ∈ Finset.range (q.2.2+1)) :
    val (smallQ (data q d B) i) = small B d i (val q) := by
  rw [Finset.mem_range] at hi
  rw [smallQ, mul_val, weight_val, sat_val, mul_val, inv_val, getD (by omega)]
  simp [small, data, div_eq_mul_inv]

theorem large_val (i : ℕ) (hi : i ∈ Finset.range q.1) :
    val (largeQ (data q d B) i) = large B i (val q) := by
  rw [Finset.mem_range] at hi
  rw [largeQ, mul_val, nat_val, getB (by omega), sat_val, sub_val, nat_val]
  rfl

theorem eval_correct (hd : GainData f B d) (hq : 0 ≤ val q) :
    val (gainEval (data q d B)) = γ B d (val q) := by
  unfold gainEval
  split
  · rename_i h
    have hp : 0 < val q := by simpa [ltQ_iff, data] using h
    rw [add_val, add_val, add_val, mul_val, nat_val, weight_val, sumQ_val, sumQ_val, γ]
    rw [← (small_summable (B := B) (d := d) (u := val q)).sum_add_tsum_nat_add (q.2.2+1),
      small_tail hd hp, tsum_eq_sum (large_zero (B := B) (val_upper q))]
    push_cast
    exact congrArg₂ (· + ·)
      (congrArg (val q + ·) (congrArg (· + 2 * weight B (q.2.2+1))
        (Finset.sum_congr rfl small_val))) (Finset.sum_congr rfl large_val)
  · rename_i h
    have hz : val q = 0 := le_antisymm (by simpa [ltQ_iff, data] using h) hq
    simp [hz, γ_zero]

end GainPolygon

theorem gain_interpolation (hB : Tail f B) (hd : GainData f B d) :
    ∃ γ, KInf γ ∧ (∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x|) ∧
      ∀ q : QCode, 0 ≤ val q →
        val (gainEval (q, (List.range (q.2.2+3)).map d, (List.range (2*q.1+6)).map B)) = γ (val q) :=
  ⟨_, GainPolygon.γ_kinf hd, GainPolygon.threshold hB hd, fun _ => GainPolygon.eval_correct hd⟩

end Rates
