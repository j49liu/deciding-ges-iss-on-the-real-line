import Rates.Fast
import Rates.FastRoots
import Rates.Transit

/-! # A family of odd drifts with prescribed exponential estimates -/

noncomputable section
namespace Rates
open Real Set

structure FastFamily (g : ℕ → ℝ → ℝ) (K : ℝ) : Prop where
  restricted : Restricted g
  zero : ∀ e, g e 0 = 0
  odd : ∀ e, Function.Odd (g e)
  slope : ∀ e, HasDerivAt (g e) (-1) 0
  inward : ∀ e, Inward (g e)
  estimate : ∀ e, Estimate (g e) K 1

/-- The force detects infinite columns. A small force far out on the line
gives a bounded column index and an upper bound from a halting computation. -/
structure ColumnEvidence (U : ℕ → ℕ → ℕ → Prop) (g : ℕ → ℝ → ℝ) : Prop where
  proper : ∀ e, ProperForce (g e) ↔ ∀ j, Set.Finite {n | U e j n}
  hit : ∃ A : ℕ, 1 ≤ A ∧ ∀ e j n, U e j n → ∃ s : ℝ, n ≤ s ∧ |g e s| ≤ (A : ℝ)*(1+j)
  recover : ∃ b : ℕ × ℕ × ℕ →. ℕ, Partrec b ∧
    (∀ e j n, U e j n → (b (e,j,n)).Dom) ∧
    ∀ e (M : ℕ) x, |g e x| < M → 8*((M:ℝ)+1) ≤ |x| →
      ∃ j n m, U e j n ∧ m ∈ b (e,j,n) ∧ j ≤ 8*M ∧ |x| ≤ (m:ℝ)+1

namespace Fast

def damping (Q : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (m C a e : ℕ) (x : ℝ) : ℝ :=
  x^2 * Q e x^2 + (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + C * L x * sin (x^m)^2

def drift (Q : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (m C a e : ℕ) (x : ℝ) : ℝ :=
  -x * damping Q L m C a e x

structure Label (L : ℝ → ℝ) : Prop where
  restricted : Restricted (fun _ => L)
  even : ∀ x, L (-x) = L x
  one_le : ∀ x, 1 ≤ L x

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N L : ℝ → ℝ}
    {m C a e : ℕ} {K : ℝ}

theorem unitLabel : Label (fun _ => 1) := ⟨.one, fun _ => rfl, fun _ => le_rfl⟩

theorem columnLabel (h : Encodes U Q N) : Label N := ⟨h.label, h.label_even, h.one_le⟩

theorem damping_restricted (hQ : Restricted Q) (hL : Label L) (hm : 0 < m) (C a : ℕ) :
    Restricted (damping Q L m C a) := by
  have hx := Restricted.time.pow 2
  have hs := Restricted.sin m hm
  exact ((hx.mul (hQ.pow 2)).add ((Restricted.one.add hx).mul
    ((Restricted.one.sub (hx.mul (hs.pow (4*a)))).pow 2))).add
    (((Restricted.natCast C).mul hL.restricted).mul (hs.pow 2))

theorem damping_even (h : Encodes U Q N) (hL : Label L) (hm : Odd m) (x : ℝ) :
    damping Q L m C a e (-x) = damping Q L m C a e x := by
  have he : Even (4*a) := ⟨2*a, by omega⟩
  simp [damping, h.even, hL.even, hm.neg_pow, he.neg_pow]

theorem damping_lower (Q : ℕ → ℝ → ℝ) (hL : Label L) (m C a e : ℕ) (x : ℝ) :
    (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + C * sin (x^m)^2 ≤ damping Q L m C a e x := by
  apply add_le_add (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (hL.one_le x)) (by positivity)

theorem damping_pos (Q : ℕ → ℝ → ℝ) (hL : Label L) (m a e : ℕ)
    (ha : 0 < a) (hC : 4 ≤ C) (x : ℝ) : 0 < damping Q L m C a e x := by
  refine lt_of_lt_of_le ?_ (damping_lower Q hL m C a e x)
  by_cases hs : sin (x^m) = 0
  · simp [hs, show 4*a ≠ 0 by omega]; positivity
  have : 0 < C := by omega
  positivity

theorem magnitude (Q : ℕ → ℝ → ℝ) (hL : Label L) (m e : ℕ)
    (ha : 0 < a) (hC : 4 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    |drift Q L m C a e x| = x * damping Q L m C a e x := by
  rw [drift, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (damping_pos _ hL _ _ _ ha hC _)]

theorem magnitude_abs {f : ℝ → ℝ} (h : Function.Odd f) (x : ℝ) : |f (|x|)| = |f x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx, h, abs_neg]

theorem phase_hit (Q : ℕ → ℝ → ℝ) (hL : Label L) (e : ℕ)
    (ha : 0 < a) (hC : 4 ≤ C) {s : ℝ} (hs : 1 ≤ s) (hv : s * sin (s^m)^(2*a) = 1) :
    |drift Q L m C a e s| = s^3 * Q e s^2 + C * L s * (s * sin (s^m)^2) := by
  have hsq : s^2 * sin (s^m)^(4*a) = 1 := by
    rw [show 4*a = (2*a)*2 by omega, pow_mul, ← mul_pow, hv, one_pow]
  rw [magnitude _ hL _ _ ha hC (by linarith), damping, hsq]
  ring

/-- The same coefficient works for the two choices of the label and
for every positive a. -/
theorem families (h : Encodes U Q N) (hm : Odd m) (hK : 1 < K) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ {L a}, Label L → 0 < a → FastFamily (drift Q L m C a) K := by
  obtain ⟨C, hC, ht⟩ := fast_transit hK
  refine ⟨C, hC, ?_⟩
  intro L a hL ha
  have hm' : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hd := damping_restricted h.q hL hm' C a
  have hf : Restricted (drift Q L m C a) := Restricted.time.neg.mul hd
  have ho (e : ℕ) : Function.Odd (drift Q L m C a e) := by
    intro x
    rw [drift, drift, damping_even h hL hm]
    ring
  have hp := damping_pos (C := C) Q hL m a
  have hi (e : ℕ) : Inward (drift Q L m C a e) := by
    intro x hx
    rw [drift, ← mul_assoc, mul_neg, neg_mul, neg_lt_zero]
    exact mul_pos (mul_self_pos.mpr hx) (hp e ha hC x)
  refine ⟨hf, fun _ => by simp [drift], ho, ?_, hi, ?_⟩
  · intro e
    have hD := (hd.sineRing.analytic_line e 0 (mem_univ _)).differentiableAt.hasDerivAt
    have h0 : damping Q L m C a e 0 = 1 := by simp [damping, zero_pow hm'.ne']
    convert (hasDerivAt_id' (0:ℝ)).neg.mul hD using 1
    · rfl
    simp [h0]
  · intro e
    have hd' : Continuous (damping Q L m C a e) := (hd.sineRing.analytic_line e).contDiff
      (n := 1) |>.continuous
    have hf' := (hf.sineRing.analytic_line e).contDiff.locallyLipschitz
    apply odd_estimate hf' (ho e) (hi e) (by linarith)
    intro r s hr hrs
    simpa only [Time, one_mul, drift, neg_mul, neg_neg] using
      ht hm' ha hd' (fun x _ => hp e ha hC x) (fun x _ => damping_lower Q hL m C a e x) hr hrs

end Fast
end Rates
