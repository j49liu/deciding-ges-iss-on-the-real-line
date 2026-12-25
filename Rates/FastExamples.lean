import Rates.FastGain
import Rates.FastForcing

/-! # Two examples with one sine and the same unforced estimate -/

noncomputable section
namespace Rates.OneSine
open Real Fast

def D (C a : ℕ) (x : ℝ) := (1+x^2)*(1-x^2*sin x^(4*a))^2 + C*sin x^2

def f (C a : ℕ) (x : ℝ) := -x * D C a x

variable {C R a : ℕ} {K : ℝ}

theorem restricted (C a : ℕ) : Restricted (fun _ => D C a) := by
  convert damping_restricted Restricted.zero unitLabel (show 0 < 1 by decide) C a using 1
  funext e x
  simp [damping, D]

theorem positive (hC : 4 ≤ C) (ha : 0 < a) (x : ℝ) : 0 < D C a x := by
  simpa [damping, D] using
    damping_pos (fun _ _ => 0) unitLabel 1 a 0 ha hC x

theorem odd (C a : ℕ) : Function.Odd (f C a) := by
  intro x
  have he : Even (4*a) := ⟨2*a, by omega⟩
  simp [f, D, he.neg_pow]

theorem slope (C a : ℕ) : HasDerivAt (f C a) (-1) 0 := by
  have hd := ((restricted C a).sineRing.analytic_line 0 0 (Set.mem_univ _)).differentiableAt
  convert (hasDerivAt_id' (0:ℝ)).neg.mul hd.hasDerivAt using 1
  · rfl
  · simp [D]

theorem nominal (hK : 1 < K) (hr : 32 ≤ R) (hr' : 2/log K ≤ R) (ha : 0 < a) :
    Nominal K (f (2*R^2) a) := by
  let C := 2*R^2
  have h32 : (32:ℝ) ≤ R := by exact_mod_cast hr
  have hC : (1024:ℝ) ≤ C := by unfold C; push_cast; nlinarith
  have h4 : 4 ≤ C := by exact_mod_cast (show (4:ℝ) ≤ C by linarith)
  have hpos := positive h4 ha
  have hi : Inward (f C a) := by
    intro x hx
    rw [f, ← mul_assoc, mul_neg, neg_mul, neg_lt_zero]
    exact mul_pos (mul_self_pos.mpr hx) (hpos x)
  have hd := restricted C a
  have hf : Restricted (fun _ => f C a) := Restricted.time.neg.mul hd
  refine ⟨⟨odd C a, slope C a, hi⟩, ?_⟩
  apply odd_estimate (hf.locLip 0) (odd C a) hi (by linarith)
  intro r s h₀ hrs
  have hb : Lower 1 a C (D C a) := by intro x _; simp [D]
  have he := transit (by linarith : (4:ℝ) ≤ R)
    (by unfold C; push_cast; exact le_rfl : 2*(R:ℝ)^2 ≤ C)
    (by decide) ha hC (hd.locLip 0).continuous.continuousOn (fun x _ => hpos x) hb h₀ hrs
  have hr₀ : 0 < (R:ℝ) := by linarith
  have hlog : 2/(R:ℝ) ≤ log K := by
    rw [div_le_iff₀ hr₀, mul_comm]
    exact (div_le_iff₀ (log_pos hK)).mp hr'
  simpa only [Time, one_mul, f, neg_mul, neg_neg, travel] using he.trans (add_le_add_right hlog _)

theorem hits (ha : 0 < a) (M : ℝ) :
    ∃ s : ℝ, M < s ∧ 1 ≤ s ∧ s*sin s^(2*a) = 1 := by
  let r := max 1 (M+1)
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨s, hs, hv⟩ := interpolate hr 0 ha
  refine ⟨s, by linarith [show M+1 ≤ r from le_max_right _ _, hs.1], hr.trans hs.1, ?_⟩
  simpa using hv

private theorem at_hit {s : ℝ} (C : ℕ) (hv : s*sin s^(2*a) = 1) :
    f C a s = - C * (s * sin s^2) := by
  have hsq : s^2 * sin s^(4*a) = 1 := by
    rw [show 4*a = (2*a)*2 by omega, pow_mul, ← mul_pow, hv, one_pow]
  rw [f, D, hsq]
  ring

theorem equilibria (C : ℕ) (M : ℝ) :
    ∃ s : ℝ, M < s ∧ f C 1 s + C = 0 := by
  obtain ⟨s, hs, -, hv⟩ := hits (show 0 < 1 by decide) M
  refine ⟨s,hs,?_⟩
  rw [at_hit C hv, show s*sin s^2 = 1 from hv]
  ring

theorem not_iss (C : ℕ) : ¬ ISS (f C 1) := by
  rintro ⟨γ,hg⟩
  obtain ⟨s,hs,he⟩ := equilibria C (γ C)
  have h := hg.hold s
  rw [eq_neg_of_add_eq_zero_left he, abs_neg, Nat.abs_cast] at h
  exact hs.not_ge ((le_abs_self _).trans h)

theorem quadratic (hK : 1 < K) (hr : 32 ≤ R) (hr' : 2/log K ≤ R) :
    Quadratic K 2 4 (f (2*R^2) 2) := by
  let C := 2*R^2
  have h4 : 4 ≤ C := by unfold C; nlinarith
  have hf : Restricted (fun _ => f C 2) := Restricted.time.neg.mul (restricted C 2)
  refine quadratic_of_threshold hK.le (by norm_num) (by norm_num)
    (hf.locLip 0) (by simp [f]) (nominal hK hr hr' (by decide)) ?_
  intro x U hU hx
  rw [← magnitude_abs (odd C 2) x, f, abs_mul, abs_neg, abs_abs,
    abs_of_pos (positive h4 (by decide) _)]
  have h1 : 2*U ≤ min |x| (√|x|) :=
    le_min (by nlinarith) ((le_sqrt (by positivity) (abs_nonneg x)).mpr (by nlinarith))
  exact h1.trans (linear_lower_bound (v := |x|) (by exact_mod_cast h4 : (4:ℝ) ≤ C)
    (abs_nonneg _) le_rfl)

theorem not_linear (C : ℕ) : ¬LinearGain (f C 2) := by
  rintro ⟨c,hc,hg⟩
  obtain ⟨s,hs,h1,hv⟩ := hits (show 0 < 2 by decide) ((c*C)^2)
  have hs₀ := one_pos.trans_le h1
  have h := hg.hold s
  have hq : (s*sin s^2)^2 = s := by
    rw [mul_pow, ← pow_mul, sq s, mul_assoc, hv, mul_one]
  have hpos : 0 < s*sin s^2 := by
    have hn : 0 ≤ s*sin s^2 := by positivity
    exact hn.lt_of_ne (by intro he; rw [← he] at hq; nlinarith)
  rw [abs_of_pos hs₀, at_hit C hv, abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hpos] at h
  change s ≤ c*(C*(s*sin s^2)) at h
  have hle : s*sin s^2 ≤ c*C := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [← sq, hq, mul_assoc]
    exact h
  exact hs.not_ge (hq.symm.le.trans (pow_le_pow_left₀ hpos.le hle 2))

/-- A single sine suffices to separate the two questions for each fixed
overshoot. The coefficient 2R² is identical in the two drifts. -/
theorem examples (hK : 1 < K) :
    ∃ R : ℕ, 32 ≤ R ∧
      Nominal K (f (2*R^2) 1) ∧ ¬ISS (f (2*R^2) 1) ∧
      Quadratic K 2 4 (f (2*R^2) 2) ∧ ¬LinearGain (f (2*R^2) 2) := by
  obtain ⟨R,hR⟩ := exists_nat_ge (max 32 (2/log K))
  obtain ⟨hr, hr'⟩ := max_le_iff.mp hR
  have hr₀ : 32 ≤ R := by exact_mod_cast hr
  exact ⟨R,hr₀,nominal hK hr₀ hr' (by decide),not_iss _,quadratic hK hr₀ hr',not_linear _⟩

end Rates.OneSine
