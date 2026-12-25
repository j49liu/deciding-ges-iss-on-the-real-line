import Rates.ForcedEval
import Rates.ForcedDefs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Constructing a gain by superposing linear ramps

Each small-input ramp reaches its full height by the next threshold.
The heights decrease geometrically, so their sum is continuous even
at zero. The large-input ramps form a locally finite sum. Adding the
identity makes the gain strictly increasing and unbounded.
-/

noncomputable section
namespace Rates
open Scalar.Numeric Set Filter Real
open scoped Topology

namespace GainPolygon

variable {B : ℕ → ℕ} {d : ℕ → QCode} {f : ℝ → ℝ} {u v : ℝ}

def sat (u : ℝ) := min 1 (max 0 u)

theorem sat_nonneg (u : ℝ) : 0 ≤ sat u :=
  le_min zero_le_one (le_max_left _ _)

theorem sat_zero (hu : u ≤ 0) : sat u = 0 := by
  simp [sat, max_eq_left hu]

theorem sat_one (hu : 1 ≤ u) : sat u = 1 :=
  min_eq_left (hu.trans (le_max_right _ _))

theorem sat_mono : Monotone sat :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

def weight (B : ℕ → ℕ) (i : ℕ) : ℝ := (1 + (B 2 : ℝ)) / 2^i

def small (B : ℕ → ℕ) (d : ℕ → QCode) (i : ℕ) (u : ℝ) :=
  weight B i * sat (u / val (d (i+1)))

def large (B : ℕ → ℕ) (i : ℕ) (u : ℝ) :=
  (B (2*i+4) : ℝ) * sat (u - i)

def γ (B : ℕ → ℕ) (d : ℕ → QCode) (u : ℝ) :=
  u + (∑' i, small B d i u) + (∑' i, large B i u)

theorem weight_nonneg (i : ℕ) : 0 ≤ weight B i := by unfold weight; positivity
theorem small_nonneg (i : ℕ) : 0 ≤ small B d i u := mul_nonneg (weight_nonneg _) (sat_nonneg _)
theorem large_nonneg (i : ℕ) : 0 ≤ large B i u := mul_nonneg (Nat.cast_nonneg _) (sat_nonneg _)

theorem bound (i : ℕ) (u : ℝ) : ‖small B d i u‖ ≤ weight B i := by
  rw [Real.norm_eq_abs, abs_of_nonneg (small_nonneg _)]
  exact mul_le_of_le_one_right (weight_nonneg _) (min_le_left _ _)

theorem weight_summable : Summable (weight B) := by
  unfold weight
  simpa only [div_eq_mul_inv, inv_pow] using
    (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (1 + (B 2 : ℝ))

theorem small_summable : Summable (fun i => small B d i u) :=
  weight_summable.of_norm_bounded (fun i => bound i u)

theorem large_zero {m : ℕ} (hm : u ≤ m) (i : ℕ) (hi : i ∉ Finset.range m) : large B i u = 0 := by
  rw [Finset.mem_range, not_lt] at hi
  have h : u ≤ i := hm.trans (Nat.cast_le.mpr hi)
  rw [large, sat_zero (sub_nonpos.mpr h), mul_zero]

theorem large_summable : Summable (fun i => large B i u) := by
  obtain ⟨m,hm⟩ := exists_nat_gt u
  exact summable_of_ne_finset_zero (large_zero hm.le)

theorem large_cont : Continuous (fun u => ∑' i, large B i u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨m,hm⟩ := exists_nat_gt u
  have hc : Continuous (fun v => ∑ i ∈ Finset.range m, large B i v) :=
    continuous_finsetSum _ (fun i _ => by unfold large sat; fun_prop)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hm] with v hv using tsum_eq_sum (large_zero hv.le)

theorem small_cont : Continuous (fun u => ∑' i, small B d i u) :=
  continuous_tsum (fun i => by unfold small sat; fun_prop) weight_summable bound

theorem γ_zero : γ B d 0 = 0 := by
  have hs (i : ℕ) : small B d i 0 = 0 := by simp [small, sat]
  have hl (i : ℕ) : large B i 0 = 0 := by
    rw [large, sat_zero (sub_nonpos.mpr (Nat.cast_nonneg i)), mul_zero]
  simp [γ, hs, hl]

theorem γ_ge : u ≤ γ B d u :=
  (le_add_of_nonneg_right (tsum_nonneg small_nonneg)).trans
    (le_add_of_nonneg_right (tsum_nonneg large_nonneg))

theorem γ_kinf (hd : GainData f B d) : KInf (γ B d) := by
  refine ⟨γ_zero, ((continuous_id'.add small_cont).add large_cont).continuousOn, ?_,
    tendsto_atTop_mono (fun _ => γ_ge) tendsto_id⟩
  intro u _ v _ huv
  have hs (i : ℕ) : small B d i u ≤ small B d i v :=
    mul_le_mul_of_nonneg_left (sat_mono (div_le_div_of_nonneg_right huv.le
      (hd (i+1)).1.le)) (weight_nonneg _)
  have hl (i : ℕ) : large B i u ≤ large B i v :=
    mul_le_mul_of_nonneg_left (sat_mono (sub_le_sub huv.le le_rfl)) (Nat.cast_nonneg _)
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le huv
    (small_summable.tsum_le_tsum hs small_summable)) (large_summable.tsum_le_tsum hl large_summable)



theorem small_le_gain (hu : 0 ≤ u) (i : ℕ) : small B d i u ≤ γ B d u := by
  have h := (small_summable (B := B) (d := d) (u := u)).le_tsum i (fun j _ => small_nonneg j)
  exact (h.trans (le_add_of_nonneg_left hu)).trans
    (le_add_of_nonneg_right (tsum_nonneg large_nonneg))

theorem large_le_gain (hu : 0 ≤ u) (i : ℕ) : large B i u ≤ γ B d u := by
  have h := (large_summable (B := B) (u := u)).le_tsum i (fun j _ => large_nonneg j)
  exact h.trans (le_add_of_nonneg_left (add_nonneg hu (tsum_nonneg small_nonneg)))

private theorem threshold_large (hB : Tail f B) (hu : 1 ≤ u) (x : ℝ) (hx : γ B d u ≤ |x|) :
    2*u ≤ |f x| := by
  let n := ⌊u-1⌋₊
  have hl : (n:ℝ) ≤ u-1 := Nat.floor_le (sub_nonneg.mpr hu)
  have hr : u-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h := (large_le_gain (show 0 ≤ u by linarith) n).trans hx
  rw [large, sat_one (by linarith : 1 ≤ u - n), mul_one] at h
  apply le_trans _ (hB _ _ h)
  push_cast
  linarith

private theorem threshold_small (hB : Tail f B) (hd : GainData f B d)
    (hu : 0 < u) (hu1 : u ≤ 1) (x : ℝ) (hx : γ B d u ≤ |x|) : 2*u ≤ |f x| := by
  by_cases hR : 1 + (B 2 : ℝ) ≤ |x|
  · have hforce := hB 2 x (by linarith)
    norm_num at hforce
    linarith
  have he : ∃ i : ℕ, val (d (i+1)) ≤ u := by
    obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1:ℝ)/2 < 1)
    refine ⟨i, (hd (i+1)).2.1.trans ?_⟩
    rw [← one_pow (i+1) (M := ℝ), ← div_pow, pow_succ]
    linarith [show 0 ≤ ((1:ℝ)/2)^i by positivity]
  let i := Nat.find he
  have hval : val (d (i+1)) ≤ u := Nat.find_spec he
  have hw := (small_le_gain hu.le i).trans hx
  rw [small, sat_one ((one_le_div (hd (i+1)).1).mpr hval), mul_one] at hw
  have hi : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega] at hw
    simp [weight] at hw
    exact hR hw
  have hub : u ≤ val (d i) := by
    have hprev : ¬ val (d (i-1+1)) ≤ u := Nat.find_min he (show i-1 < i by omega)
    rw [Nat.sub_add_cancel hi] at hprev
    exact (lt_of_not_ge hprev).le
  exact (mul_le_mul_of_nonneg_left hub zero_le_two).trans ((hd i).2.2 x hw (le_of_not_ge hR))

theorem threshold (hB : Tail f B) (hd : GainData f B d) (u : ℝ) (hu : 0 ≤ u)
    (x : ℝ) (hx : γ B d u ≤ |x|) : 2*u ≤ |f x| := by
  rcases hu.eq_or_lt with rfl|hu
  · simp
  rcases le_total u 1 with h|h
  · exact threshold_small hB hd hu h x hx
  · exact threshold_large hB h x hx

end GainPolygon

end Rates
