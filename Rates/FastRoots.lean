import Rates.EncodingDefs

/-!
# Matching the fast phase near an encoded root

An interval of length 8/r^k suffices for a full turn of the phase x^(k+1).
We choose k large enough that this step changes each label by a bounded
amount and keeps s³ Q(s)² bounded, uniformly in the program index.
-/

noncomputable section
namespace Rates.Fast
open Real Set

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}

/-- The phase crosses any specified sine value in a short interval.
This is the phase argument from Scalar.CurveApprox. -/
private theorem match_phase {r : ℝ} (hr : 1 ≤ r) (k : ℕ) (v : ℝ) :
    ∃ s ∈ Icc r (r + 8/r^k), sin (s^(k+1)) = sin v := by
  have hr₀ : 0 < r := by linarith
  let b := r + 8 / r^k
  have hrb : r ≤ b := le_add_of_nonneg_right (by positivity)
  have hinc : r^(k+1) + 8 ≤ b^(k+1) := by
    calc
      _ = r^k * b := by dsimp [b]; rw [pow_succ]; field_simp
      _ ≤ b^k * b := by gcongr
      _ = _ := (pow_succ b k).symm
  obtain ⟨j, ⟨hj, hj'⟩, -⟩ :=
    existsUnique_add_zsmul_mem_Ico Real.two_pi_pos v (r^(k+1))
  have hv : v + j • (2 * π) ∈ Icc (r^(k+1)) (b^(k+1)) :=
    ⟨hj, by linarith [pi_lt_four]⟩
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc hrb
    (f := fun x : ℝ => x^(k+1)) (by fun_prop) hv
  refine ⟨s, hs, ?_⟩
  change s^(k+1) = _ at h
  rw [h, sin_periodic.zsmul j v]

theorem interpolate {r : ℝ} (hr : 1 ≤ r) (k : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ s ∈ Icc r (r + 8/r^k), s * sin (s^(k+1))^(2*a) = 1 := by
  obtain ⟨y, hy, hy'⟩ := match_phase hr k 0
  obtain ⟨z, hz, hz'⟩ := match_phase hr k (π/2)
  have hc : Continuous (fun x : ℝ => x * sin (x^(k+1))^(2*a)) := by fun_prop
  apply isPreconnected_Icc.intermediate_value hy hz hc.continuousOn
  simp [hy', hz', show 2 * a ≠ 0 by omega, hr.trans hz.1]

private theorem change_bound {F : ℕ → ℝ → ℝ} (h : Restricted F) :
    ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧
    ∀ {e k : ℕ} {r s : ℝ}, 1 ≤ r → e ≤ r → d ≤ k → s ∈ Icc r (r + 8/r^k) →
      r^2 * |F e s - F e r| ≤ B := by
  obtain ⟨C, d, hC, hD⟩ := h.derivative_bound 1
  simp only [iteratedDeriv_one] at hD
  refine ⟨d+2, C * 11^d * 8, by positivity, ?_⟩
  intro e k r s hr he hk hs
  have hr₀ : 0 < r := by linarith
  have hrs := hs.1
  have hstep : (s-r) * r^k ≤ 8 := (le_div_iff₀ (by positivity)).mp (by linarith [hs.2])
  have hs' : s ≤ r + 8 := by
    have hpow : 1 ≤ r^k := one_le_pow₀ hr
    nlinarith
  have hd (t : ℝ) (_ht : t ∈ Icc r s) : DifferentiableAt ℝ (F e) t :=
    (h.sineRing.analytic_line e t (mem_univ _)).differentiableAt
  have hb (t : ℝ) (ht : t ∈ Icc r s) : ‖deriv (F e) t‖ ≤ C * (11*r)^d := by
    rw [Real.norm_eq_abs]
    refine (hD e t).trans ?_
    gcongr
    rw [abs_of_nonneg (hr₀.le.trans ht.1)]
    linarith [ht.2]
  have hd' := (convex_Icc r s).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrs)] at hd'
  calc
    _ ≤ r^2 * (C * (11*r)^d * (s-r)) := by gcongr
    _ = C * 11^d * ((s-r)*r^(d+2)) := by rw [mul_pow,pow_add]; ring
    _ ≤ C * 11^d * ((s-r)*r^k) := by
      have : 0 ≤ s-r := sub_nonneg.mpr hrs
      gcongr
    _ ≤ _ := by gcongr

/-- A single odd exponent works for both drifts. The bound is uniform
over all triples, including their labels. -/
structure Nearby (U : ℕ → ℕ → ℕ → Prop) (Q : ℕ → ℝ → ℝ) (N : ℝ → ℝ)
    (m : ℕ) (B : ℝ) : Prop where
  odd : Odd m
  large : 3 ≤ m
  nonneg : 0 ≤ B
  hit : ∀ {e j n a : ℕ}, U e j n → 0 < a →
    ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ s * sin (s^m)^(2*a) = 1 ∧
      s^3 * (Q e s)^2 ≤ B ∧ N s ≤ 40 * (1+j) + B

theorem nearby (h : Encodes U Q N) : ∃ m B, Nearby U Q N m B := by
  obtain ⟨d, C, hC, hc⟩ := change_bound h.q
  obtain ⟨p, L, hL, hl⟩ := change_bound h.label
  let k := 2*(d+p+4)
  refine ⟨k+1, 9^3*C^2 + L, ⟨d+p+4, by dsimp [k]⟩, by dsimp [k]; omega, by positivity, ?_⟩
  intro e j n a hu ha
  obtain ⟨r, hr, he, hj, hn, hq, hN⟩ := h.large e j n hu
  obtain ⟨s, hs, hs'⟩ := interpolate hr k ha
  have hr₀ : 0 < r := by linarith
  have hc' := hc hr he (by dsimp [k]; omega : d ≤ k) hs
  rw [hq, sub_zero] at hc'
  have hl' : r^2 * |N s - N r| ≤ L := hl hr he (by dsimp [k]; omega : p ≤ k) hs
  refine ⟨s, hr.trans hs.1, hj.trans hs.1, hn.trans hs.1, hs', ?_, ?_⟩
  · have hstep : 8/r^k ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hr)
    have hs9 : s ≤ 9*r := by linarith [hs.2]
    have hs₀ := hr₀.trans_le hs.1
    calc
      _ ≤ (9*r)^3 * (Q e s)^2 := by gcongr
      _ ≤ (9*r)^3 * (Q e s)^2 * r := le_mul_of_one_le_right (by positivity) hr
      _ = 9^3 * (r^2 * |Q e s|)^2 := by rw [mul_pow _ (|Q e s|), sq_abs]; ring
      _ ≤ 9^3*C^2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_right hL
  · have : N s - N r ≤ L := (le_abs_self _).trans
      ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)).trans hl')
    linarith [sq_nonneg C]

end Rates.Fast
