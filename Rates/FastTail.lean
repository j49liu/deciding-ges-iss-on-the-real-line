import Rates.Fast

/-!
# Integrable tails of the reciprocal damping

The growth-bounded examples need a stronger estimate on the time spent
far from zero. A second correction, with a narrower arctangent transition,
bounds the entire transit time on a tail by 18/√r.
-/

noncomputable section
namespace Rates.Fast.Tail
open Real Set intervalIntegral MeasureTheory

def correction (m n : ℕ) (x : ℝ) : ℝ :=
  let v := x ^ m
  let q := sin v
  q * cos v * arctan (x * √x * (x * q ^ n - 1)/32) / (m * v * √x)

def slope (m n x w v q p u : ℝ) : ℝ :=
  let y := x * w * (u - 1)/32
  (p^2 - q^2 - q*p/v - q*p/(2*m*v)) * arctan y / w +
  (n * x * u * p^2 + x * q * p * (5*u-3)/(2*m*v)) / (32*(1+y^2))

def normalized (m n : ℕ) (x : ℝ) : ℝ :=
  slope m n x (√x) (x ^ m) (sin (x ^ m)) (cos (x ^ m)) (x * sin (x ^ m) ^ n)

def primitive (m n : ℕ) (x : ℝ) := correction m n x - 16/√x

variable {x : ℝ} {m n a : ℕ}

private theorem sqrt_deriv (hx : 0 < x) : HasDerivAt sqrt (√x/(2*x)) x := by
  have hs := sqrt_pos.mpr hx
  convert Real.hasDerivAt_sqrt hx.ne' using 1
  field_simp
  exact sq_sqrt hx.le

set_option maxHeartbeats 700000 in
theorem correction_deriv (hx : 0 < x) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (correction m n) (normalized m n x / x) x := by
  have hw := sqrt_deriv hx
  have hv := deriv_pow hx hm
  have hq := hv.sin
  have hp := hv.cos
  have hy := (((hasDerivAt_id' x).fun_mul hw).fun_mul (((hasDerivAt_id' x).fun_mul
    (hq.fun_pow n)).sub_const 1)).div_const 32
  have hnum := (hq.fun_mul hp).fun_mul hy.arctan
  have hden := (hv.const_mul (m : ℝ)).fun_mul hw
  have h := hnum.fun_div hden (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold normalized slope
  dsimp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp
  ring

theorem primitive_deriv (hx : 0 < x) (hm : 0 < m) (hn : 0 < n) :
    HasDerivAt (primitive m n) ((normalized m n x + 8/√x)/x) x := by
  have hs := sqrt_pos.mpr hx
  convert (correction_deriv hx hm hn).sub ((hasDerivAt_const x (16:ℝ)).fun_div (sqrt_deriv hx) hs.ne') using 1
  · rfl
  field_simp
  ring

theorem primitive_bound (hx : 1 ≤ x) (hm : 0 < m) (n : ℕ) :
    -18/√x ≤ primitive m n x ∧ primitive m n x ≤ 0 := by
  have hw : 0 < √x := by positivity
  have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1 : 1 ≤ m * x^m := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hx)
  have hb : |correction m n x| ≤ 2/√x := by
    unfold correction
    dsimp
    rw [abs_div, abs_of_pos (by positivity : 0 < (m:ℝ) * x^m * √x), abs_mul]
    calc
      _ ≤ 1 * 2 / (m*x^m*√x) := by gcongr; exact sin_cos _; exact abs_arctan _
      _ ≤ _ := by rw [one_mul]; gcongr; exact le_mul_of_one_le_left hw.le h1
  unfold primitive
  obtain ⟨hh,hh'⟩ := abs_le.mp hb
  field_simp at hh hh'
  constructor <;> field_simp <;> linarith


private theorem error1 {m v : ℝ} (y : ℝ) (hm : 1 ≤ m) (hv : 1 ≤ v) :
    -6 ≤ (cos v^2 - sin v^2 - sin v*cos v/v - sin v*cos v/(2*m*v)) * arctan y := by
  have hb (t : ℝ) (ht : 1 ≤ t) : |sin v*cos v/t| ≤ 1 := by
    have ht₀ : 0 < t := by linarith
    rw [abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀, one_mul]
    exact (sin_cos v).trans ht
  have hv' := abs_le.mp (hb v hv)
  have hm' := abs_le.mp (hb _ (show 1 ≤ 2*m*v by nlinarith))
  have h : |cos v^2 - sin v^2 - sin v*cos v/v - sin v*cos v/(2*m*v)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sin_sq_add_cos_sq v]
  apply (abs_le.mp _).1
  rw [abs_mul]
  exact (mul_le_mul h (abs_arctan y) (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem error2 {m v w u : ℝ} (y : ℝ) (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hv : x^3 ≤ v) (hw : 0 < w) (hw' : w ≤ x) (hu : 0 ≤ u) (hu' : u ≤ x) :
    -(1/w) ≤ x * sin v * cos v * (5*u-3)/(2*m*v) / (32*(1+y^2)) := by
  have hv₀ : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hmv : x^3 ≤ m*v := hv.trans (le_mul_of_one_le_left hv₀.le hm)
  have hu1 : |5*u-3| ≤ 8*x := by rw [abs_le]; constructor <;> linarith
  apply (abs_le.mp _).1
  rw [div_div, abs_div, abs_of_pos (by positivity : 0 < 2*m*v * (32*(1+y^2)))]
  rw [div_le_div_iff₀ (by positivity) hw, mul_assoc x (sin v) (cos v), abs_mul, abs_mul,
    abs_of_pos (show 0 < x by linarith)]
  calc
    _ ≤ x * 1 * (8*x) * x := by gcongr; exact sin_cos _
    _ ≤ 64*(m*v) := by linarith [show 0 ≤ x^3 by positivity]
    _ ≤ _ := by nlinarith only [show 0 ≤ m*v*y^2 by positivity]

private theorem main_term {m v n w u : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hv : x^3 ≤ v) (hw : 0 < w) (hw' : w ≤ x) (hu : 0 ≤ u) (hu' : u ≤ x) :
    n * x * u * cos v^2 / (32*(1+(x*w*(u-1)/32)^2)) + 1/w ≤
      slope m n x w v (sin v) (cos v) u + 8/w := by
  let y := x*w*(u-1)/32
  have h1 := div_le_div_of_nonneg_right (error1 y hm ((one_le_pow₀ hx).trans hv)) hw.le
  have h2 := error2 y hm hx hv hw hw' hu hu'
  unfold slope
  dsimp
  rw [add_div (_ * _ * _ * _^2)]
  unfold y at h1 h2
  rw [div_eq_mul_inv (-6)] at h1
  rw [div_eq_mul_inv 1] at h2
  rw [div_eq_mul_inv 1 w, div_eq_mul_inv 8 w]
  linarith

private theorem small {u v w D : ℝ} (hx : 16 ≤ x)
    (hD : D < w) (hw : w^2 = x) (hw' : w ≤ x)
    (hu : 0 ≤ u) (h : (1+x^2)*(1-u^2)^2 ≤ D)
    (h1 : x * sin v^4 ≤ u) (h2 : 1024*u ≤ x*D) :
    1/2 ≤ u ∧ 1/2 ≤ cos v^2 ∧ 32*(1+(x*w*(u-1)/32)^2) ≤ x*D/4 := by
  have hx₀ : 0 < x := by linarith
  have hs : (x*(u-1))^2 ≤ D := by
    apply le_trans _ h
    rw [mul_pow, show (1 - u ^ 2) ^ 2 = (u - 1) ^ 2 * (u + 1) ^ 2 by ring]
    exact mul_le_mul (by linarith) (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (by linarith))) (sq_nonneg _) (by positivity)
  have hdist : |x*(u-1)| ≤ x/2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; nlinarith)
  obtain ⟨hl,hr⟩ := abs_le.mp hdist
  have hl' : 1/2 ≤ u := by nlinarith
  refine ⟨hl', ?_, ?_⟩
  · have h4 : sin v^4 ≤ 1/4 := by
      have : u ≤ 2 := by nlinarith
      nlinarith
    have hq : sin v^2 ≤ 1/2 := by nlinarith [sq_nonneg (sin v^2-1/2)]
    linarith [sin_sq_add_cos_sq v]
  · have he : (x*w*(u-1)/32)^2 = x*(x*(u-1))^2/1024 := by
      rw [div_pow, mul_pow, mul_pow, hw]
      ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hs hx₀.le]

theorem estimate {D C : ℝ} (hm : 3 ≤ m) (ha : 0 < a) (ha' : a ≤ 2) (hC : 1024 ≤ C)
    (hx : 16 ≤ x) (hp : 0 < D)
    (h : (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + C * sin (x^m)^2 ≤ D) :
    1/D ≤ normalized m (2*a) x + 8/√x := by
  let v := x^m
  let u := x * sin v^(2*a)
  have hx1 : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hw := sqrt_pos.mpr hx₀
  have hw' : √x ≤ x := sqrt_le_iff.mpr ⟨hx₀.le, by nlinarith⟩
  obtain ⟨hs,hs'⟩ := sin_even ha v
  have hu : 0 ≤ u := mul_nonneg hx₀.le hs
  have hu' : u ≤ x :=
    mul_le_of_le_one_right hx₀.le (hs'.trans (sin_sq_le_one v))
  have hmain := main_term (n := ((2*a:ℕ):ℝ)) (Nat.one_le_cast.mpr (by omega : 1 ≤ m))
    hx1 (pow_le_pow_right₀ hx1 hm) hw hw' hu hu'
  apply le_trans _ hmain
  rcases le_or_gt (√x) D with hlarge | hlarge
  · exact (one_div_le_one_div_of_le hw hlarge).trans (le_add_of_nonneg_left (by positivity))
  have hd : (1+x^2)*(1-u^2)^2 ≤ D := by
    have hc : 0 < C := by linarith
    apply le_trans _ h
    unfold u v
    rw [mul_pow, ← pow_mul, show 2*a*2 = 4*a by omega]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : x * sin v^4 ≤ u := by
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    rw [show 4 = 2*2 by decide, pow_mul, pow_mul]
    exact pow_le_pow_of_le_one (sq_nonneg _) (sin_sq_le_one _) ha'
  have h2 : 1024*u ≤ x*D := by
    have hsml : 1024 * sin v^2 ≤ D :=
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
        ((le_add_of_nonneg_left (by positivity)).trans h)
    unfold u
    linarith [mul_le_mul_of_nonneg_left hsml hx₀.le, mul_le_mul_of_nonneg_left hs' hx₀.le]
  obtain ⟨hul,hp2,hy⟩ := small hx hlarge (sq_sqrt hx₀.le) hw' hu hd h1 h2
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ 1*x*(1/2)*(1/2)*D := by linarith
    _ ≤ _ := by
      have hn : (1:ℝ) ≤ ↑(2*a:ℕ) := Nat.one_le_cast.mpr (by omega)
      gcongr

theorem transit {F D : ℝ → ℝ} {C r s : ℝ} (hm : 3 ≤ m) (ha : 0 < a)
    (ha' : a ≤ 2) (hC : 1024 ≤ C) (h : Continuous F) (hp : ∀ x, 0 < F x)
    (hD : ∀ x, 0 < D x) (hb : Lower m a C D) (hc : ∀ x, 1/F x ≤ 1 + 1/D x)
    (hr : 16 ≤ r) (hrs : r ≤ s) :
    (∫ x in r..s, travel F x) ≤ log s - log r + 18/√r := by
  have hr₀ : 0 < r := by linarith
  have hm' : 0 < m := by omega
  have hd (x : ℝ) (hx : 0 < x) := (hasDerivAt_log hx.ne').fun_add
    (primitive_deriv hx hm' (show 0 < 2*a by omega))
  have he : (∫ x in r..s, travel F x) ≤
      log s + primitive m (2*a) s - (log r + primitive m (2*a) r) := by
    apply integral_le_sub_of_hasDeriv_right_of_le
      (g := fun x => log x + primitive m (2*a) x)
      (g' := fun x => x⁻¹ + (normalized m (2*a) x + 8/√x)/x) hrs
    · exact fun x hx => (hd x (hr₀.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (hr₀.trans hx.1)).hasDerivWithinAt
    · exact (travel_continuous h.continuousOn (fun x _ => hp x) hr₀).integrableOn_Icc
    intro x hx
    have hx₀ := hr₀.trans hx.1
    have hh := estimate hm ha ha' hC (hr.trans hx.1.le) (hD x) (hb x hx₀)
    have h1 := div_le_div_of_nonneg_right (le_trans (hc x) (add_le_add_right hh 1)) hx₀.le
    rwa [add_div, one_div x, div_div, one_div, mul_comm (F x)] at h1
  have hr1 : 1 ≤ r := by linarith
  have hp1 := (primitive_bound hr1 hm' (2*a)).1
  have hp2 := (primitive_bound (hr1.trans hrs) hm' (2*a)).2
  rw [neg_div] at hp1
  linarith

end Rates.Fast.Tail
