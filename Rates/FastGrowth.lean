import Rates.FastSaturation
import Rates.FastForcing

/-! # The two forcing reductions with a pointwise bound on the drift -/

noncomputable section
namespace Rates
open Real Set

structure GrowthFamily (g : ℕ → ℝ → ℝ) (K : ℝ) : Prop where
  exponential : Exponential g
  zero : ∀ e, g e 0 = 0
  odd : ∀ e, Function.Odd (g e)
  slope : ∀ e, HasDerivAt (g e) (-1) 0
  inward : ∀ e, Inward (g e)
  estimate : ∀ e, Estimate (g e) K 1
  growth : ∀ e x, |g e x| ≤ |x|

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N L : ℝ → ℝ}
    {m C a k : ℕ} {K B : ℝ}

namespace Fast
open Saturate

def bounded (Q : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (m C a k e : ℕ) (x : ℝ) :=
  -x * saturate (damping Q L m C a e) k x

theorem growth_families (h : Encodes U Q N) (hB : Nearby U Q N m B) (hK : 1 < K)
    (hC : 1024 ≤ C) :
    ∃ k : ℕ, 0 < k ∧ ∀ {L a}, Label L → 0 < a → a ≤ 2 → GrowthFamily (bounded Q L m C a k) K := by
  obtain ⟨k, hk, ht⟩ := Saturate.transit hK
  refine ⟨k, hk, ?_⟩
  intro L a hL ha ha'
  have hm : 0 < m := lt_of_lt_of_le (by decide) hB.large
  have hd := damping_restricted h.q hL hm C a
  have hs := exponential hd k
  have hf : Exponential (bounded Q L m C a k) := .mul Exponential.time.neg hs
  have ho (e : ℕ) : Function.Odd (bounded Q L m C a k e) := by
    intro x
    simp [bounded, saturate, damping_even h hL hB.odd]
  have hp (e : ℕ) (x : ℝ) := damping_pos Q hL m a e ha (by omega : 4 ≤ C) x
  have hi (e : ℕ) : Inward (bounded Q L m C a k e) := by
    intro x hx
    rw [bounded, ← mul_assoc, mul_neg, neg_mul, neg_lt_zero]
    exact mul_pos (mul_self_pos.mpr hx) (pos (hp e x) _)
  refine ⟨hf, fun _ => by simp [bounded], ho, ?_, hi, ?_, ?_⟩
  · intro e
    have hD := (hs.analytic e 0 (mem_univ _)).differentiableAt.hasDerivAt
    convert (hasDerivAt_id' (0:ℝ)).neg.mul hD using 1
    · rfl
    simp [saturate, zero_pow hk.ne']
  · intro e
    have hd' : Continuous (damping Q L m C a e) :=
      ((hd.sineRing.analytic_line e).contDiff (n := 1)).continuous
    apply odd_estimate (hf.analytic e).contDiff.locallyLipschitz (ho e) (hi e) (by linarith)
    intro r s hr hrs
    simpa only [Time, one_mul, bounded, neg_mul, neg_neg, travel] using
      ht hd' (hp e) hB.large ha ha' (by exact_mod_cast hC : (1024:ℝ) ≤ C)
        (fun x _ => damping_lower Q hL m C a e x) hr hrs
  · intro e x
    rw [bounded, abs_mul, abs_neg, abs_of_pos (pos (hp e x) k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (le_one _ _ _)

theorem compare_lower (Q : ℕ → ℝ → ℝ) (hL : Label L) (m k e : ℕ)
    (ha : 0 < a) (hC : 4 ≤ C) (x : ℝ) :
    min |x| |drift Q L m C a e x| ≤ 2 * |bounded Q L m C a k e x| := by
  let D := damping Q L m C a e
  have hp : 0 < D x := damping_pos Q hL m a e ha hC x
  have hs : D x / (1+D x) ≤ saturate D k x := lower hp k
  rw [bounded, drift, abs_mul, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (pos hp k)]
  rcases le_total 1 (D x) with h1 | h1
  · have h2 : 1/2 ≤ D x / (1+D x) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    apply le_trans (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_left (h2.trans hs) (abs_nonneg x)]
  · have h2 : D x / 2 ≤ D x / (1+D x) :=
      div_le_div_of_nonneg_left hp.le (by positivity) (by linarith)
    apply le_trans (min_le_right _ _)
    change |x| * D x ≤ 2 * (|x| * saturate D k x)
    linarith [mul_le_mul_of_nonneg_left (h2.trans hs) (abs_nonneg x)]

theorem compare_upper (Q : ℕ → ℝ → ℝ) (hL : Label L) (m k e : ℕ)
    (ha : 0 < a) (hC : 4 ≤ C) (x : ℝ) :
    |bounded Q L m C a k e x| ≤ |drift Q L m C a e x| + k := by
  have hp := damping_pos Q hL m a e ha hC x
  have hb : |x| * exp (-(x^2)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    nlinarith [add_one_le_exp (x^2), sq_nonneg (|x|-1/2), sq_abs x]
  rw [bounded, drift, abs_mul, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (pos hp k)]
  linarith [mul_le_mul_of_nonneg_left (upper hp k) (abs_nonneg x),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

theorem bounded_sector (h : Encodes U Q N) (hB : Nearby U Q N m B)
    (hC : 4 ≤ C) (k e : ℕ) (hu : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) :
    ∃ c : ℝ, 0 < c ∧ Sector (bounded Q (fun _ => 1) m C 2 k e) c := by
  obtain ⟨c, hc, hs⟩ := sector_of_finite h hB.odd hC hu
  refine ⟨1+c, by positivity, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let D := damping Q (fun _ => 1) m C 2 e
  have hp : 0 < D x := damping_pos Q unitLabel m 2 e (by decide) hC x
  have h1 : 1 ≤ c*D x := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hx)).mp
    have hh := hs x
    change x^2 ≤ -c*x*(-x*D x) at hh
    linarith
  have h2 : 1/(1+c) ≤ D x/(1+D x) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have h3 := (div_le_iff₀ (by positivity)).mp (h2.trans (lower hp k))
  change x^2 ≤ -(1+c)*x*(-x*saturate D k x)
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg x)]

end Fast
open Fast

theorem Encodes.growth_column (h : Encodes U Q N) (hK : 1 < K) :
    ∃ g : ℕ → ℝ → ℝ, GrowthFamily g K ∧ ColumnEvidence U g := by
  obtain ⟨m, B, hB⟩ := nearby h
  obtain ⟨k, -, hfamily⟩ := growth_families h hB hK (le_refl 1024)
  have hL := columnLabel h
  have ha : 0 < 1 := by decide
  have hC : 4 ≤ 1024 := by decide
  have hf := hfamily hL ha (by decide)
  let g := bounded Q N m 1024 1 k
  have hrec := column_recover (g := g) (m := m) h hC (by
    intro e M x hx hfar
    have hlow := compare_lower Q hL m k e ha hC (|x|)
    rw [abs_abs, magnitude_abs (hf.odd e) x] at hlow
    have hsmall : min |x| |drift Q N m 1024 1 e (|x|)| < 2*(M:ℝ) :=
      hlow.trans_lt (mul_lt_mul_of_pos_left hx (by norm_num))
    exact (min_lt_iff.mp hsmall).resolve_left (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  obtain ⟨A, hA, hh⟩ := column_hit h hB hC
  have hhit (e j n : ℕ) (hu : U e j n) :
      ∃ s : ℝ, n ≤ s ∧ |g e s| ≤ ((A+k:ℕ):ℝ)*(1+j) := by
    obtain ⟨s, hn, hs⟩ := hh e j n hu
    refine ⟨s, hn, (compare_upper Q hL m k e ha hC s).trans ?_⟩
    push_cast
    linarith [show 0 ≤ (k:ℝ)*j by positivity]
  refine ⟨_, hf, ?_, ⟨A+k, by omega, hhit⟩, hrec⟩
  obtain ⟨b, -, -, hb⟩ := hrec
  exact fun e => ⟨fun hg => all_finite hg (hhit e), proper (hb e)⟩

theorem Encodes.growth_linear (h : Encodes U Q N) (hK : 1 < K) :
    ∃ g : ℕ → ℝ → ℝ, GrowthFamily g K ∧
    (∀ e x V, 0 ≤ V → 4*V+16*V^2 ≤ |x| → 2*V ≤ |g e x|) ∧
    (∀ e, (∃ c : ℝ, 0 < c ∧ Sector (g e) c) ↔ Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) ∧
    ∃ A : ℕ, 1 ≤ A ∧ ∀ e j n, U e j n →
      ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ |g e s| ≤ (A:ℝ)*√s := by
  obtain ⟨m, B, hB⟩ := nearby h
  obtain ⟨k, -, hfamily⟩ := growth_families h hB hK (le_refl 1024)
  have ha : 0 < 2 := by decide
  have hC : 4 ≤ 1024 := by decide
  have hf := hfamily unitLabel ha (by decide)
  let g := bounded Q (fun _ => 1) m 1024 2 k
  obtain ⟨A, hA, hh⟩ := linear_hit hB hC
  have hhit (e j n : ℕ) (hu : U e j n) :
      ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ |g e s| ≤ ((A+k:ℕ):ℝ)*√s := by
    obtain ⟨s, hs, hj, hn, he⟩ := hh e j n hu
    refine ⟨s, hs, hj, hn, (compare_upper Q unitLabel m k e ha hC s).trans ?_⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hs) (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨_, hf, ?_, ?_, A+k, by omega, hhit⟩
  · intro e x V hV hx
    have hlow := compare_lower Q unitLabel m k e ha hC (|x|)
    rw [abs_abs, magnitude_abs (hf.odd e) x, magnitude _ unitLabel _ _ ha hC (abs_nonneg _)] at hlow
    have h1 : 4*V ≤ min |x| (√|x|) :=
      le_min (by nlinarith) ((Real.le_sqrt (by positivity) (abs_nonneg x)).mpr (by nlinarith))
    have h2 := linear_lower_bound (by norm_num : (4:ℝ) ≤ (1024:ℕ)) (abs_nonneg x)
      (damping_lower Q unitLabel m 1024 2 e _)
    have h3 := (le_min (h1.trans (min_le_left _ _)) (h1.trans h2)).trans hlow
    linarith
  · exact fun e => ⟨fun ⟨_,hc,hs⟩ => finite_of_hits (hhit e) hc hs, bounded_sector h hB hC k e⟩

end Rates
