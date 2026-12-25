import Rates.FastTail
import Rates.FastSyntax

/-! # Saturation of the damping and preservation of the transit bound -/

noncomputable section
namespace Rates.Fast
open Real Set intervalIntegral Filter

/-- Analytic saturation in the linear growth construction. -/
def saturate (D : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  1 - (1 - exp (-(x^2)))^k * exp (-D x)

namespace Saturate

variable {D : ℝ → ℝ} {x T : ℝ} {k : ℕ}

theorem exponential {d : ℕ → ℝ → ℝ} (h : Restricted d) (k : ℕ) :
    Exponential (fun e => saturate (d e) k) :=
  .sub .one (((Exponential.one.sub (Exponential.time.pow 2).neg.exp).pow k).mul
    h.exponential.neg.exp)

theorem interval (x : ℝ) :
    0 ≤ 1 - exp (-(x^2)) ∧ 1 - exp (-(x^2)) ≤ 1 := by
  constructor
  · rw [sub_nonneg, exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  · linarith [exp_pos (-(x^2))]

theorem lower (hD : 0 < D x) (k : ℕ) : D x/(1+D x) ≤ saturate D k x := by
  obtain ⟨h0,h1⟩ := interval x
  have h2 : (1 - exp (-(x^2)))^k ≤ 1 := pow_le_one₀ h0 h1
  have he : exp (-D x) ≤ 1/(1+D x) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (D x)])
  unfold saturate
  have hm := mul_le_mul h2 he (exp_pos _).le (by norm_num)
  have hid : D x/(1+D x) + 1/(1+D x) = 1 := by field_simp; ring
  linarith

theorem pos (hD : 0 < D x) (k : ℕ) : 0 < saturate D k x :=
  lt_of_lt_of_le (by positivity) (lower hD k)

theorem inverse (hD : 0 < D x) (k : ℕ) : 1/saturate D k x ≤ 1 + 1/D x := by
  refine (one_div_le_one_div_of_le (by positivity) (lower hD k)).trans ?_
  field_simp
  linarith

theorem le_one (D : ℝ → ℝ) (k : ℕ) (x : ℝ) : saturate D k x ≤ 1 := by
  have h := (interval x).1
  exact sub_le_self _ (by positivity)

theorem upper (hD : 0 < D x) (k : ℕ) : saturate D k x ≤ D x + k * exp (-(x^2)) := by
  have h := one_add_mul_le_pow (a := - exp (-(x^2))) (by linarith [(interval x).1]) k
  rw [← sub_eq_add_neg, mul_neg] at h
  have he : exp (-D x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (-D x)).le
  have hh' := mul_le_mul_of_nonneg_left he (show 0 ≤ k * exp (-(x^2)) by positivity)
  unfold saturate
  linarith [add_one_le_exp (-D x)]

theorem core_inverse (hD : 0 < D x) (hx : 0 ≤ x) (hxT : x ≤ T) (k : ℕ) :
    1/saturate D (k+1) x ≤ 1 + ((1-exp (-(T^2)))^k / exp (-(T^2))) * x^2 := by
  let q := 1-exp (-(T^2))
  have hq : 0 ≤ q := (interval T).1
  have hq1 : q ≤ 1 := (interval T).2
  have hw := (interval x).1
  have hwt : 1-exp (-(x^2)) ≤ q := by
    unfold q
    gcongr
  have hw' : 1-exp (-(x^2)) ≤ x^2 := by linarith [add_one_le_exp (-(x^2))]
  have he : exp (-D x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hsub : 1 - saturate D (k+1) x ≤ q^k*x^2 := by
    unfold saturate
    rw [sub_sub_cancel, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) he).trans (by gcongr)
  have hmin : exp (-(T^2)) ≤ saturate D (k+1) x := by
    have hpow : (1 - exp (-(x^2)))^(k+1) ≤ q :=
      (pow_le_of_le_one hw (interval x).2 (by omega)).trans hwt
    have hh := mul_le_of_le_one_right (pow_nonneg hw (k+1)) he
    unfold saturate
    unfold q at hpow
    linarith
  rw [div_le_iff₀ (pos hD _), add_mul, one_mul, ← sub_le_iff_le_add']
  apply le_trans hsub
  calc
    _ = q^k / exp (-(T^2)) * x^2 * exp (-(T^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

private theorem core {F : ℝ → ℝ} {r s A : ℝ} (h : Continuous F)
    (hp : ∀ x, 0 < F x) (hA : 0 ≤ A) (hb : ∀ x, 0 ≤ x → x ≤ T → 1/F x ≤ 1 + A*x^2)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ T) :
    (∫ x in r..s, travel F x) ≤ log s - log r + A*T^2/2 := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => log y + A*y^2/2) (x⁻¹ + A*x) x := by
    convert (hasDerivAt_log hx.ne').fun_add (((hasDerivAt_pow 2 x).const_mul A).div_const 2) using 1
    norm_num
    ring
  have he : (∫ x in r..s, travel F x) ≤ log s + A*s^2/2 - (log r + A*r^2/2) := by
    apply integral_le_sub_of_hasDeriv_right_of_le (g := fun y => log y + A*y^2/2)
      (g' := fun x => x⁻¹ + A*x) hrs
    · exact fun x hx => (hd x (hr.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (hr.trans hx.1)).hasDerivWithinAt
    · exact (travel_continuous h.continuousOn (fun x _ => hp x) hr).integrableOn_Icc
    intro x hx
    have hx₀ := hr.trans hx.1
    have hfx := hp x
    have hi := hb x hx₀.le (hx.2.le.trans hs)
    unfold travel
    field_simp at hi ⊢
    linarith
  have hs₀ := hr.trans_le hrs
  have hs' : A*s^2 ≤ A*T^2 := by gcongr
  linarith [show 0 ≤ A*r^2 by positivity]

theorem transit {K : ℝ} (hK : 1 < K) :
    ∃ k : ℕ, 0 < k ∧ ∀ {m a : ℕ} {C : ℝ} {D : ℝ → ℝ}, Continuous D → (∀ x, 0 < D x) →
    3 ≤ m → 0 < a → a ≤ 2 → 1024 ≤ C → Lower m a C D →
    ∀ {r s : ℝ}, 0 < r → r ≤ s →
      (∫ x in r..s, travel (saturate D k) x) ≤ log (s/r) + log K := by
  have hK' := log_pos hK
  let T := max 16 ((36/log K)^2)
  have hT : 16 ≤ T := le_max_left _ _
  have ht : 0 < T := by linarith
  have hsqrt : 36/log K ≤ √T := (le_sqrt (by positivity) ht.le).mpr (le_max_right _ _)
  have htail : 18/√T ≤ log K / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hK'] at hsqrt
    linarith
  let q := 1 - exp (-(T^2))
  have hq : 0 ≤ q := (interval T).1
  have hq1 : q < 1 := sub_lt_self _ (exp_pos _)
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).div_const
    (exp (-(T^2)))).mul_const (T^2))
  simp only [zero_div,zero_mul] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hK')).exists
  let A := q^k / exp (-(T^2))
  change A*T^2 < log K at hk
  refine ⟨k+1, by omega, ?_⟩
  intro m a C D hd hD hm ha ha' hC hb r s hr hrs
  have hf : Continuous (saturate D (k+1)) := by unfold saturate; fun_prop
  have hp (x : ℝ) := pos (hD x) (k+1)
  have h1 {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ T) :
      (∫ x in r..s, travel (saturate D (k+1)) x) ≤ log s - log r + log K/2 := by
    apply le_trans (core (A := A) hf hp (by positivity)
      (fun x hx hx' => core_inverse (hD x) hx hx' k) hr hrs hs)
    linarith
  have h2 {r s : ℝ} (hr : T ≤ r) (hrs : r ≤ s) :
      (∫ x in r..s, travel (saturate D (k+1)) x) ≤ log s - log r + log K/2 := by
    apply le_trans (Tail.transit hm ha ha' hC hf hp hD hb
      (fun x => inverse (hD x) (k+1)) (hT.trans hr) hrs)
    exact add_le_add_right ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (sqrt_le_sqrt hr)).trans htail) _
  rw [log_div (hr.trans_le hrs).ne' hr.ne']
  rcases le_total T r with hrr | hrr
  · linarith [h2 hrr hrs]
  rcases le_total s T with hss | hss
  · linarith [h1 hr hrs hss]
  have hi {p q : ℝ} (hp' : 0 < p) (hpq : p ≤ q) :=
    travel_integrable hf.continuousOn (fun x _ => hp x) hp' hpq
  rw [← integral_add_adjacent_intervals (hi hr hrr) (hi ht hss)]
  linarith [h1 hr hrr le_rfl, h2 le_rfl hss]

end Saturate
end Rates.Fast
