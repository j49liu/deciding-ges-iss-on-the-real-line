import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform transit estimate for oscillatory damping

For the bound in Lemma 5.1, we use a direct comparison with a primitive
instead of summing the contributions of short intervals. The correction
to the logarithm is uniformly small on a tail. Its derivative is large
at the points where the damping is small.
-/

noncomputable section
namespace Rates
open Real Set MeasureTheory intervalIntegral

namespace Fast

/-- The correction to the logarithm. The phase is v = x^m, and n = 2a. -/
def correction (m n : ℕ) (x : ℝ) : ℝ :=
  let v := x ^ m
  let q := sin v
  let p := cos v
  q * p * arctan (x * (x * q ^ n - 1)) / (32 * m * v)

/-- The normalized derivative of the correction. At a point where u = 1
the denominator of the second term equals one. -/
def slope (m n x v q p u : ℝ) : ℝ :=
  let y := x * (u - 1)
  (p ^ 2 - q ^ 2 - q * p / v) * arctan y +
    (n * x * u * p ^ 2 + x / (m * v) * q * p * (2 * u - 1)) / (1 + y ^ 2)

def normalized (m n : ℕ) (x : ℝ) : ℝ :=
  slope m n x (x ^ m) (sin (x ^ m)) (cos (x ^ m)) (x * sin (x ^ m) ^ n)

theorem deriv_pow {x : ℝ} {m : ℕ} (hx : 0 < x) (hm : 0 < m) :
    HasDerivAt (fun y => y ^ m) (m * x ^ m / x) x := by
  convert hasDerivAt_pow m x using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ, Nat.succ_sub_one, ← mul_assoc, mul_div_cancel_right₀ _ hx.ne']

theorem correction_deriv {x : ℝ} {m n : ℕ} (hx : 0 < x) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (correction m n) (normalized m n x / (32 * x)) x := by
  have hv := deriv_pow hx hm
  have hq := hv.sin
  have hp := hv.cos
  have hy := (hasDerivAt_id' x).fun_mul (((hasDerivAt_id' x).fun_mul
    (hq.fun_pow n)).sub_const 1)
  have hnum := (hq.fun_mul hp).fun_mul hy.arctan
  have hden := hv.const_mul (32 * (m : ℝ))
  have h := hnum.fun_div hden (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold normalized slope
  dsimp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp
  ring

theorem abs_arctan (x : ℝ) : |arctan x| ≤ 2 := by
  apply abs_le.mpr
  constructor
  · linarith [neg_pi_div_two_lt_arctan x, pi_lt_four]
  · linarith [arctan_lt_pi_div_two x, pi_lt_four]

theorem sin_cos (v : ℝ) : |sin v * cos v| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (abs_sin_le_one v) (abs_cos_le_one v)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem correction_bound {x : ℝ} {m : ℕ} (n : ℕ) (hx : 1 ≤ x) (hm : 0 < m) :
    |correction m n x| ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hxv := le_self_pow₀ hx hm.ne'
  unfold correction
  dsimp
  rw [abs_div, abs_of_pos (by positivity : 0 < 32 * (m:ℝ) * x ^ m)]
  rw [abs_mul]
  apply (div_le_div_iff₀ (by positivity) hx0).mpr
  calc
    _ ≤ 1 * 2 * x := by gcongr; exact sin_cos _; exact abs_arctan _
    _ ≤ _ := by nlinarith

/-- Error from differentiating the phase and the reciprocal amplitude. -/
private theorem phase_error {y v : ℝ} (hv : 1 ≤ v) :
    -4 ≤ (cos v ^ 2 - sin v ^ 2 - sin v * cos v / v) * arctan y := by
  have h : |cos v ^ 2 - sin v ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sin_sq_add_cos_sq v]
  have h' : |sin v * cos v / v| ≤ 1 := by
    have hv0 : 0 < v := by linarith
    rw [abs_div, abs_of_pos hv0, div_le_iff₀ hv0, one_mul]
    exact (sin_cos v).trans hv
  have h'' : |cos v ^ 2 - sin v ^ 2 - sin v * cos v / v| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith)
  exact (abs_le.mp (by
    rw [abs_mul]
    exact (mul_le_mul h'' (abs_arctan y) (abs_nonneg _) (by norm_num)).trans
      (by norm_num) : |(cos v ^ 2 - sin v ^ 2 - sin v * cos v / v) * arctan y| ≤ 4)).1

private theorem scale_error {m x v : ℝ} (u : ℝ) (hm : 1 ≤ m)
    (hx : 1 ≤ x) (hxv : x ≤ v) :
    -2 ≤ x / (m * v) * sin v * cos v * (2 * u - 1) / (1 + (x * (u - 1)) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hmv : x ≤ m * v := hxv.trans (le_mul_of_one_le_left (by linarith) hm)
  have h : |x / (m * v)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hx0.le (hx0.le.trans hmv)), div_le_one (hx0.trans_le hmv)]
    exact hmv
  have h' : |x / (m * v) * sin v * cos v| ≤ 1 := by
    rw [mul_assoc, abs_mul]
    simpa using mul_le_mul h (sin_cos v) (abs_nonneg _) (by norm_num)
  have hsq : (u - 1) ^ 2 ≤ (x * (u - 1)) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hx)
  have h'' : |2 * u - 1| ≤ 2 * (1 + (x * (u - 1)) ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (2*u-3), sq_nonneg (2*u-1)]
  apply (abs_le.mp _).1
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + (x * (u - 1)) ^ 2),
    abs_mul, div_le_iff₀ (by positivity)]
  exact (mul_le_mul h' h'' (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])

theorem slope_lower {m n x v : ℝ} (u : ℝ) (hm : 1 ≤ m) (hx : 1 ≤ x) (hxv : x ≤ v) :
    n * x * u * cos v ^ 2 / (1 + (x * (u - 1)) ^ 2) - 6 ≤
      slope m n x v (sin v) (cos v) u := by
  have h := phase_error (y := x * (u - 1)) (hx.trans hxv)
  have h' := scale_error u hm hx hxv
  unfold slope
  dsimp
  rw [add_div]
  linarith

/-- If the denominator is small, u must be close to one. -/
private theorem localization {x u D : ℝ} (hx : 4 ≤ x) (hu : 0 ≤ u)
    (h : (1 + x ^ 2) * (1 - u ^ 2) ^ 2 ≤ D) (hD : D < 2) :
    1 / 2 ≤ u ∧ 1 + (x * (u - 1)) ^ 2 ≤ 3 := by
  have hsq : (x * (u - 1)) ^ 2 ≤ D := by
    apply le_trans _ h
    rw [mul_pow, show (1 - u ^ 2) ^ 2 = (u - 1) ^ 2 * (u + 1) ^ 2 by ring]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by linarith))) (sq_nonneg _) (by positivity)
  refine ⟨?_, by linarith⟩
  by_contra! hlt
  have : x * (u-1) ≤ -2 := by nlinarith
  nlinarith

theorem sin_even {a : ℕ} (ha : 0 < a) (v : ℝ) :
    0 ≤ sin v ^ (2 * a) ∧ sin v ^ (2 * a) ≤ sin v ^ 2 := by
  rw [pow_mul]
  exact ⟨by positivity, pow_le_of_le_one (sq_nonneg _) (sin_sq_le_one v) ha.ne'⟩

private theorem damp_bound {C x D v : ℝ} {a : ℕ} (hC : 1024 ≤ C)
    (hx : 4 ≤ x) (ha : 0 < a)
    (h : (1 + x ^ 2) * (1 - x ^ 2 * sin v ^ (4*a)) ^ 2 + C * sin v ^ 2 ≤ D) :
    let u := x * sin v ^ (2*a)
    0 ≤ u ∧ (D < 2 → 1 / 2 ≤ u ∧ 1 + (x * (u - 1)) ^ 2 ≤ 3 ∧
      1 / 2 ≤ cos v ^ 2 ∧ 512 ≤ x * D) := by
  obtain ⟨hs, hs'⟩ := sin_even ha v
  have hx0 : 0 < x := by linarith
  have hC0 : 0 < C := by linarith
  let u := x * sin v ^ (2*a)
  have hu : 0 ≤ u := mul_nonneg hx0.le hs
  refine ⟨hu, fun hD => ?_⟩
  have hu2 : x ^ 2 * sin v ^ (4*a) = u^2 := by
    unfold u
    rw [mul_pow, ← pow_mul, show 2 * a * 2 = 4 * a by omega]
  rw [hu2] at h
  have hu_low := localization hx hu
    (le_trans (le_add_of_nonneg_right (by positivity)) h) hD
  have hsmall : 1024 * sin v ^ 2 ≤ D :=
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
      ((le_add_of_nonneg_left (by positivity)).trans h)
  refine ⟨hu_low.1, hu_low.2, by linarith [sin_sq_add_cos_sq v], ?_⟩
  have hu' : u ≤ x * sin v ^ 2 := mul_le_mul_of_nonneg_left hs' hx0.le
  linarith [mul_le_mul_of_nonneg_left hsmall hx0.le, hu_low.1]

/-- There is enough positive slope to compensate for small damping. -/
theorem compensate {m a : ℕ} {C x D : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hC : 1024 ≤ C) (hx : 4 ≤ x) (hD : 0 < D)
    (h : (1 + x ^ 2) * (1 - x ^ 2 * sin (x ^ m) ^ (4*a)) ^ 2 +
      C * sin (x ^ m) ^ 2 ≤ D) :
    (x * D)⁻¹ ≤ x⁻¹ + normalized m (2*a) x / (32*x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let u := x * sin (x ^ m) ^ (2*a)
  have hs : (↑(2*a) : ℝ) * x * u * cos (x ^ m) ^ 2 / (1 + (x * (u - 1)) ^ 2) - 6 ≤
      normalized m (2*a) x := slope_lower u (Nat.one_le_cast.mpr hm) hx1
        (le_self_pow₀ hx1 hm.ne')
  have hn : (1 : ℝ) ≤ ↑(2*a) := Nat.one_le_cast.mpr (by omega)
  obtain ⟨hu0,hloc⟩ := damp_bound hC hx ha h
  change 0 ≤ u at hu0
  have hfin : 1 / D ≤ 1 + normalized m (2*a) x / 32 := by
    by_cases hlarge : 2 ≤ D
    · have hn0 : 0 ≤ ↑(2*a : ℕ) * x * u * cos (x ^ m) ^ 2 / (1 + (x * (u - 1)) ^ 2) :=
        by positivity
      linarith [one_div_le_one_div_of_le (by norm_num) hlarge]
    obtain ⟨hu, hy, hp, hxd⟩ := hloc (lt_of_not_ge hlarge)
    change 1 / 2 ≤ u at hu
    change 1 + (x * (u - 1)) ^ 2 ≤ 3 at hy
    have hnum : x / 4 ≤ ↑(2*a : ℕ) * x * u * cos (x ^ m) ^ 2 := by
      calc
        _ = 1 * x * (1 / 2) * (1 / 2) := by ring
        _ ≤ _ := by gcongr
    have hquot : x / 12 ≤ ↑(2*a : ℕ) * x * u * cos (x ^ m) ^ 2 /
        (1 + (x * (u - 1)) ^ 2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) (by linarith)
    have hi : 1 / D ≤ x / 512 := (div_le_iff₀ hD).mpr (by linarith)
    linarith
  field_simp
  field_simp at hfin
  linarith

theorem local_bound {C R x v : ℝ} {a : ℕ}
    (hR : 2 * R ^ 2 ≤ C) (ha : 0 < a) (hx : 0 ≤ x) (hxR : x ≤ R) :
    1 ≤ (1 + x ^ 2) * (1 - x ^ 2 * sin v ^ (4*a)) ^ 2 + C * sin v ^ 2 := by
  have hs : sin v ^ (4*a) ≤ sin v ^ 2 := by
    simpa [show 2 * (2*a) = 4*a by omega] using (sin_even (show 0 < 2*a by omega) v).2
  have hl : 2 * x ^ 2 ≤ C := by nlinarith
  have hq : 2 * x ^ 2 * sin v ^ (4*a) ≤ C * sin v ^ 2 :=
    mul_le_mul hl hs (Even.pow_nonneg (by exact ⟨2*a, by omega⟩) _) (by nlinarith)
  let z := x ^ 2 * sin v ^ (4*a)
  have : 2 * z ≤ C * sin v ^ 2 := by unfold z; linarith
  change 1 ≤ (1 + x ^ 2) * (1 - z) ^ 2 + _
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-z)), sq_nonneg z]

variable {m a : ℕ} {C : ℝ} {D : ℝ → ℝ}

def Lower (m a : ℕ) (C : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + C*sin (x^m)^2 ≤ D x

def travel (D : ℝ → ℝ) (x : ℝ) := (x * D x)⁻¹

theorem travel_continuous {r s : ℝ} (h : ContinuousOn D (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < D x) (hr : 0 < r) :
    ContinuousOn (travel D) (Icc r s) := by
  have hpos (x : ℝ) (hx : x ∈ Icc r s) := hr.trans_le hx.1
  apply (continuousOn_id.mul (h.mono (fun x hx => hpos x hx))).inv₀
  intro x hx
  exact mul_ne_zero (hpos x hx).ne' (hp x (hpos x hx)).ne'

theorem travel_integrable {r s : ℝ} (h : ContinuousOn D (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < D x) (hr : 0 < r) (hrs : r ≤ s) :
    IntervalIntegrable (travel D) volume r s :=
  (travel_continuous h hp hr).intervalIntegrable_of_Icc hrs

/-- Local estimate on the core, where damping is at least one. -/
private theorem core {R r s : ℝ} (hR : 2 * R ^ 2 ≤ C)
    (ha : 0 < a) (h : ContinuousOn D (Ioi 0)) (hp : ∀ x, 0 < x → 0 < D x)
    (hb : Lower m a C D) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ R) :
    (∫ x in r..s, travel D x) ≤ log s - log r := by
  apply integral_le_sub_of_hasDeriv_right_of_le (g' := fun x => x⁻¹) hrs
  · intro x hx
    exact (hasDerivAt_log (hr.trans_le hx.1).ne').continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_log (hr.trans hx.1).ne').hasDerivWithinAt
  · exact (travel_continuous h hp hr).integrableOn_Icc
  intro x hx
  have hx0 := hr.trans hx.1
  have h1 : 1 ≤ D x := (local_bound hR ha hx0.le (hx.2.le.trans hs)).trans (hb x hx0)
  exact one_div_le_one_div_of_le hx0 (le_mul_of_one_le_right hx0.le h1) |>.trans_eq
    (one_div x) |>.trans' (le_of_eq (one_div _).symm)

/-- Tail estimate from the perturbed logarithm. -/
private theorem tail {R r s : ℝ} (hR : 4 ≤ R)
    (hm : 0 < m) (ha : 0 < a) (hC : 1024 ≤ C)
    (h : ContinuousOn D (Ioi 0)) (hp : ∀ x, 0 < x → 0 < D x)
    (hb : Lower m a C D) (hr : R ≤ r) (hrs : r ≤ s) :
    (∫ x in r..s, travel D x) ≤ log s - log r + 2 / R := by
  have hr0 : 0 < r := by linarith
  have hsR : R ≤ s := hr.trans hrs
  have hd (x : ℝ) (hx : 0 < x) :=
    (hasDerivAt_log hx.ne').fun_add (correction_deriv hx hm (show 0 < 2*a by omega))
  have hsub : (∫ x in r..s, travel D x) ≤
      log s + correction m (2*a) s - (log r + correction m (2*a) r) := by
    apply integral_le_sub_of_hasDeriv_right_of_le
      (g := fun x => log x + correction m (2*a) x)
      (g' := fun x => x⁻¹ + normalized m (2*a) x / (32*x)) hrs
    · exact fun x hx => (hd x (hr0.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (hr0.trans hx.1)).hasDerivWithinAt
    · exact (travel_continuous h hp hr0).integrableOn_Icc
    exact fun x hx => compensate hm ha hC (hR.trans (hr.trans hx.1.le))
      (hp x (hr0.trans hx.1)) (hb x (hr0.trans hx.1))
  have bound (x : ℝ) (hx : R ≤ x) : |correction m (2*a) x| ≤ 1 / R :=
    (correction_bound _ (by linarith) hm).trans
      (one_div_le_one_div_of_le (by linarith) hx)
  rw [show (2:ℝ) / R = 1/R + 1/R by ring]
  linarith [(abs_le.mp (bound s hsR)).2, (abs_le.mp (bound r hr)).1]

/-- Piecewise comparison. The excess over the nominal logarithmic transit
time is bounded by the oscillation of the correction on the tail. -/
theorem transit {R r s : ℝ} (hR : 4 ≤ R) (hR' : 2 * R ^ 2 ≤ C)
    (hm : 0 < m) (ha : 0 < a) (hC : 1024 ≤ C)
    (h : ContinuousOn D (Ioi 0)) (hp : ∀ x, 0 < x → 0 < D x)
    (hb : Lower m a C D) (hr : 0 < r) (hrs : r ≤ s) :
    (∫ x in r..s, travel D x) ≤ log (s/r) + 2 / R := by
  rw [log_div (hr.trans_le hrs).ne' hr.ne']
  have hR0 : 0 < R := by linarith
  rcases le_total R r with hrr | hrr
  · exact tail hR hm ha hC h hp hb hrr hrs
  rcases le_total s R with hss | hss
  · exact (core hR' ha h hp hb hr hrs hss).trans (le_add_of_nonneg_right (by positivity))
  rw [← integral_add_adjacent_intervals (travel_integrable h hp hr hrr)
    (travel_integrable h hp hR0 hss)]
  linarith [core hR' ha h hp hb hr hrr le_rfl, tail hR hm ha hC h hp hb le_rfl hss]

end Fast

/-- Lemma 5.1, uniform in both exponents. In particular the same coefficient
suffices in the examples in Section 8. -/
theorem fast_transit {K : ℝ} (hK : 1 < K) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ {m a : ℕ}, 0 < m → 0 < a → ∀ {D : ℝ → ℝ}, Continuous D →
      (∀ x : ℝ, 0 < x → 0 < D x) →
      (∀ x : ℝ, 0 < x →
        (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + (C:ℝ)*sin (x^m)^2 ≤ D x) →
      ∀ {r s : ℝ}, 0 < r → r ≤ s →
      (∫ x in r..s, (x * D x)⁻¹) ≤ log (s / r) + log K := by
  let R := max 4 (2 / log K)
  have hR : 4 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hK0 := log_pos hK
  have heps : 2 / R ≤ log K := by
    rw [div_le_iff₀ hR0, mul_comm]
    exact (div_le_iff₀ hK0).mp (le_max_right _ _)
  obtain ⟨C, hC⟩ := exists_nat_ge (max 1024 (2 * R ^ 2))
  obtain ⟨hc, hc'⟩ := max_le_iff.mp hC
  have h4 : (4:ℝ) ≤ C := by linarith
  refine ⟨C, by exact_mod_cast h4, ?_⟩
  intro m a hm ha D h hp hb r s hr hrs
  exact (Fast.transit hR hc' hm ha hc h.continuousOn hp hb hr hrs).trans
    (add_le_add_right heps _)

end Rates
