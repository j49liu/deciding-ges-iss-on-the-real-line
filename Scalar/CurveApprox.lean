import Mathlib

/-!
# Quantitative approximation by a trigonometric curve

Lemma 5.2 of *Deciding stability on the real line*. A phase shift chosen
to interpolate the next coordinate moves all earlier ones by at most a
constant times the reciprocal of the starting time.
-/

noncomputable section
namespace Scalar

open Set Real

/-- The coordinate indexed by zero has phase `t`. -/
def harmonic (i : ℕ) (t : ℝ) : ℝ := t * sin (t ^ (2*i + 1))

theorem harmonic_even (i : ℕ) (t : ℝ) : harmonic i (-t) = harmonic i t := by
  have ho : Odd (2*i + 1) := ⟨i, by omega⟩
  simp [harmonic, ho.neg_pow]

theorem harmonic_analytic (i : ℕ) (t : ℝ) : AnalyticAt ℝ (harmonic i) t :=
  analyticAt_id.mul (Real.analyticAt_sin.comp (analyticAt_id.pow _))

/-- Any prescribed phase modulo a period occurs during a short step. -/
private theorem match_phase {a : ℝ} (ha : 1 ≤ a) (p : ℕ) (u : ℝ) :
    ∃ s ∈ Icc a (a + 8 / a^p), sin (s^(p+1)) = sin u := by
  have ha₀ : 0 < a := by linarith
  let b := a + 8 / a^p
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hinc : a^(p+1) + 8 ≤ b^(p+1) := by
    calc
      _ = a^p * b := by dsimp [b]; rw [pow_succ]; field_simp
      _ ≤ b^p * b := by gcongr
      _ = _ := (pow_succ b p).symm
  obtain ⟨m, ⟨h₁, h₂⟩, -⟩ :=
    existsUnique_add_zsmul_mem_Ico Real.two_pi_pos u (a^(p+1))
  have hu : u + m • (2 * π) ∈ Icc (a^(p+1)) (b^(p+1)) :=
    ⟨h₁, by linarith [pi_lt_four]⟩
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hab
    (f := fun x : ℝ => x^(p+1)) (by fun_prop) hu
  refine ⟨s, hs, ?_⟩
  change s^(p+1) = _ at heq
  rw [heq, sin_periodic.zsmul m u]

/-- A new coordinate can be matched exactly if the starting time dominates
the size of the target. -/
theorem harmonic_interpolate {a x : ℝ} (ha : 1 ≤ a) (hx : |x| ≤ a) (i : ℕ) :
    ∃ s ∈ Icc a (a + 8 / a^(2*i)), harmonic i s = x := by
  obtain ⟨s, hs, hs'⟩ := match_phase ha (2*i) (-(π/2))
  obtain ⟨u, hu, hu'⟩ := match_phase ha (2*i) (π/2)
  have hc : Continuous (harmonic i) := continuous_iff_continuousAt.mpr
    fun t => (harmonic_analytic i t).continuousAt
  apply isPreconnected_Icc.intermediate_value hs hu hc.continuousOn
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  simp only [mem_Icc, harmonic, hs', hu', sin_neg, sin_pi_div_two, mul_neg, mul_one]
  exact ⟨by linarith [hs.1], hx₂.trans hu.1⟩

private theorem phase_difference {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : ℕ) :
    b^(p+1) - a^(p+1) ≤ ((p:ℝ)+1) * b^p * (b-a) := by
  have hb := ha.trans hab
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      _ = b * (b^(p+1) - a^(p+1)) + a^(p+1) * (b-a) := by
        rw [pow_succ _ (p+1), pow_succ _ (p+1)]; ring
      _ ≤ b * (((p:ℝ)+1) * b^p * (b-a)) + b^(p+1) * (b-a) := by
        gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

private theorem harmonic_difference {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (i : ℕ) :
    |harmonic i b - harmonic i a| ≤
      ((2*i:ℝ)+2) * b^(2*i+1) * (b-a) := by
  have ha₀ : 0 ≤ a := by linarith
  have hb := ha₀.trans hab
  have hp : a^(2*i+1) ≤ b^(2*i+1) := by gcongr
  have hs := Real.abs_sin_sub_sin_le (b^(2*i+1)) (a^(2*i+1))
  rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hs
  have hd := hs.trans (phase_difference ha₀ hab (2*i))
  have h1 : 1 ≤ b^(2*i+1) := one_le_pow₀ (ha.trans hab)
  calc
    _ ≤ |b * sin (b^(2*i+1)) - b * sin (a^(2*i+1))| +
        |b * sin (a^(2*i+1)) - a * sin (a^(2*i+1))| := abs_sub_le _ _ _
    _ = b * |sin (b^(2*i+1)) - sin (a^(2*i+1))| +
        (b-a) * |sin (a^(2*i+1))| := by
          rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hb,
            abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ b * ((((2*i:ℕ):ℝ)+1) * b^(2*i) * (b-a)) +
        (b-a) * b^(2*i+1) := by
          have ht := (abs_sin_le_one (a^(2*i+1))).trans h1
          gcongr
    _ = _ := by push_cast; rw [pow_succ]; ring

/-- The perturbation at a later stage is small in every preceding coordinate. -/
private theorem harmonic_step {T a b C : ℝ} {i n : ℕ} (hi : i < n)
    (hT : 1 ≤ T) (hTa : T ≤ a) (ha : a ≤ T+C) (hC : 1 ≤ C)
    (hb : b ∈ Icc a (a+8/a^(2*n))) :
    b ≤ T+C+8 ∧ |harmonic i b - harmonic i a| * T ≤
      ((2*n:ℝ)+2) * (C+9)^(2*n) * 8 := by
  have ha₁ := hT.trans hTa
  have ha₀ : 0 < a := by linarith
  have hT₀ : 0 < T := by linarith
  have hC₀ : 0 < C := by linarith
  have hba := hb.1
  have hb₁ := ha₁.trans hba
  have hb₀ : 0 < b := by linarith
  have hgap : (b-a) * a^(2*n) ≤ 8 :=
    (le_div_iff₀ (by positivity)).mp (by linarith [hb.2])
  have hgap' : (b-a) * T^(2*n) ≤ 8 :=
    le_trans (by gcongr) hgap
  have hx : b ≤ T+C+8 := by
    have : (b-a) * 1 ≤ (b-a) * a^(2*n) :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ ha₁) (sub_nonneg.mpr hba)
    linarith
  have hy : b ≤ (C+9)*T := by nlinarith
  have hpower : b^(2*i+1) * T ≤ (C+9)^(2*n) * T^(2*n) := by
    calc
      _ ≤ b^(2*i+1) * b := by gcongr; exact hTa.trans hba
      _ = b^(2*i+1+1) := (pow_succ _ _).symm
      _ ≤ b^(2*n) := pow_le_pow_right₀ hb₁ (by omega)
      _ ≤ ((C+9)*T)^(2*n) := by gcongr
      _ = _ := mul_pow _ _ _
  refine ⟨hx, ?_⟩
  calc
    _ ≤ (((2*i:ℝ)+2)*b^(2*i+1)*(b-a))*T := by
      exact mul_le_mul_of_nonneg_right (harmonic_difference ha₁ hba i) hT₀.le
    _ = ((2*i:ℝ)+2) * (b^(2*i+1)*T) * (b-a) := by ring
    _ ≤ ((2*n:ℝ)+2) * ((C+9)^(2*n)*T^(2*n)) * (b-a) := by
      have : (i:ℝ) ≤ n := by exact_mod_cast hi.le
      gcongr
    _ = ((2*n:ℝ)+2) * (C+9)^(2*n) * ((b-a)*T^(2*n)) := by ring
    _ ≤ _ := by gcongr

variable {ι : Type} [Fintype ι]

private theorem approximate_prefix (k : ι → ℕ) (hk : Function.Injective k) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ι → ℝ) (T : ℝ), 1 ≤ T → ‖X‖ ≤ T →
      ∃ t ∈ Icc T (T+C), ∀ i, k i < n → |harmonic (k i) t - X i| * T ≤ C := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun _ T _ _ => ⟨T, ⟨le_rfl, by linarith⟩, ?_⟩⟩
    exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    have hC₀ : 0 < C := by linarith
    let D := ((2*n:ℝ)+2) * (C+9)^(2*n) * 8
    have hD : 0 ≤ D := by unfold D; positivity
    refine ⟨C + 8 + D, by linarith, ?_⟩
    intro X T hT hX
    obtain ⟨a, ⟨hTa, ha⟩, herr⟩ := h X T hT hX
    by_cases hn : ∃ j, k j = n
    · obtain ⟨j, hj⟩ := hn
      have hx : |X j| ≤ a := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm X j).trans (hX.trans hTa)
      obtain ⟨b, hb, heq⟩ := harmonic_interpolate (hT.trans hTa) hx n
      have hba := hb.1
      have hshort : 8 / a^(2*n) ≤ 8 :=
        div_le_self (by norm_num) (one_le_pow₀ (hT.trans hTa))
      refine ⟨b, ⟨hTa.trans hba, by linarith [hb.2]⟩, ?_⟩
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hkn | hkn
      · have hij := hk (hkn.trans hj.symm)
        rw [hij, hj, heq, sub_self, abs_zero, zero_mul]
        linarith
      · have hstep : |harmonic (k i) b - harmonic (k i) a| * T ≤ D :=
          (harmonic_step hkn hT hTa ha hC hb).2
        have hdiff := mul_le_mul_of_nonneg_right
          (abs_sub_le (harmonic (k i) b) (harmonic (k i) a) (X i)) (show 0 ≤ T by linarith)
        rw [add_mul] at hdiff
        linarith [herr i hkn]
    · refine ⟨a, ⟨hTa, by linarith⟩, ?_⟩
      intro i hi
      have : k i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun he => hn ⟨i, he⟩)
      linarith [herr i this]

/-- Quantitative approximation of a prescribed finite point. The bound holds
already for starting times at least one that dominate the target norm. -/
theorem approximate_harmonics (k : ι → ℕ) (hk : Function.Injective k)
    (N : ℕ) (hN : ∀ i, k i < N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ι → ℝ) (T : ℝ), 1 ≤ T → ‖X‖ ≤ T →
      ∃ t ∈ Icc T (T+C), ‖(fun i => harmonic (k i) t) - X‖ ≤ C / T := by
  obtain ⟨C, hC, h⟩ := approximate_prefix k hk N
  refine ⟨C, hC, ?_⟩
  intro X T hT hX
  have hT₀ : 0 < T := by linarith
  have hC₀ : 0 < C := by linarith
  obtain ⟨t, ht, herr⟩ := h X T hT hX
  refine ⟨t, ht, (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)⟩
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀ hT₀).2 (herr i (hN i))

end Scalar
