import Rates.Encoding.Polynomial

/-! A uniform scale that makes the cost of elapsed time small compared with
the reward for reaching a witness. -/

noncomputable section
namespace Rates.Encoding
open Real Scalar
variable {ι : Type} [Fintype ι]

def scale (M b e : ℕ) (X : ι → ℝ) : ℝ :=
  M * (1 + (e:ℝ) + ∑ i, X i ^ 2)^b

theorem scale_pos {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ) (X : ι → ℝ) :
    0 < scale M b e X := by
  unfold scale
  positivity

private theorem norm_sq_le_sum_sq (Y : ι → ℝ) : ‖Y‖ ^ 2 ≤ ∑ i, Y i ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => Y j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem compare_scale {X Y : ι → ℝ} (e : ℕ) (h : ‖Y-X‖ ≤ 1) :
    2 + (e:ℝ) + 2 * ‖X‖ + ‖X‖^2 ≤ 8 * (1 + (e:ℝ) + ∑ i, Y i ^ 2) := by
  have hXY : ‖X‖ ≤ ‖Y‖ + 1 := by
    have h' := norm_sub_norm_le X Y
    rw [norm_sub_rev] at h'
    linarith
  have hsq : ‖X‖^2 ≤ (‖Y‖ + 1)^2 := by gcongr
  nlinarith [norm_sq_le_sum_sq Y, sq_nonneg (‖X‖-1), sq_nonneg (‖Y‖-1),
    Nat.cast_nonneg (α := ℝ) e, sq_nonneg ‖Y‖]

/-- Choose a starting time depending on the witness, but a multiplier and
exponent independent of both the parameter and the witness. -/
theorem sufficient_scale {H : ℕ → (ι → ℝ) → ℝ} (hH : Good H) {C : ℝ} (hC : 1 ≤ C) :
    ∃ M b : ℕ, 1 ≤ (M:ℝ) ∧ ∀ e X, H e X ≤ 1/4 →
      ∃ T : ℝ, 1 ≤ T ∧ (e:ℝ) ≤ T ∧ ‖X‖ ≤ T ∧ ‖X‖^2 ≤ T ∧
        ∀ Y, ‖Y-X‖ ≤ C / T →
          ‖Y-X‖ ≤ 1/2 ∧ H e Y ≤ 1/2 ∧ 2 * (T+C) ≤ scale M b e Y := by
  obtain ⟨B, hB, d, hBnd⟩ := hH.ring.polynomial_lipschitz
  have hC₀ : 0 < C := by linarith
  let K := 1 + 2*C + 4*B*C
  have hK : 1 ≤ K := by dsimp [K]; nlinarith
  have hK₀ : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * K * 8^(d+1))
  have hM₁ : 1 ≤ (M:ℝ) :=
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ 4*K by linarith)
      (one_le_pow₀ (by norm_num : 1 ≤ (8:ℝ)))).trans hM
  refine ⟨M, d+1, hM₁, ?_⟩
  intro e X hx
  let A := 2 + (e:ℝ) + 2 * ‖X‖ + ‖X‖^2
  have he : 0 ≤ (e:ℝ) := by positivity
  have hx₀ := norm_nonneg X
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hA₀ : 0 < A := by linarith
  let T := K * A^(d+1)
  have hAT : A ≤ T :=
    calc
      A = 1 * A^1 := by simp
      _ ≤ K * A^(d+1) := by gcongr; omega
  have hT : 1 ≤ T := hA.trans hAT
  have hT₀ : 0 < T := by linarith
  have hCT : 2*C ≤ T := calc
    2*C ≤ K := by dsimp [K]; nlinarith
    _ = K * 1 := by ring
    _ ≤ T := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) hK₀.le
  refine ⟨T, hT, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ hAT; dsimp [A]; nlinarith
  · apply le_trans _ hAT; dsimp [A]; nlinarith
  · apply le_trans _ hAT; dsimp [A]; nlinarith
  intro Y hy
  refine ⟨hy.trans ((div_le_iff₀ hT₀).mpr (by linarith)), ?_⟩
  have hy₁ : ‖Y-X‖ ≤ 1 := hy.trans ((div_le_one hT₀).2 (by linarith))
  have hY : 1 + (e:ℝ) + ‖Y‖ + ‖X‖ ≤ A := by
    dsimp [A]; nlinarith [norm_sub_norm_le Y X]
  constructor
  · have hdiff : |H e Y - H e X| ≤ 1/4 := calc
      _ ≤ _ := hBnd e Y X
      _ ≤ B * A^d * (C / T) := by gcongr
      _ = (B * A^d * C) / T := by ring
      _ ≤ 1/4 := by
        apply (div_le_iff₀ hT₀).2
        have hk : B * C ≤ K / 4 := by dsimp [K]; linarith
        calc
          _ = B * C * A^d := by ring
          _ ≤ (K/4) * A^(d+1) := by gcongr; omega
          _ = _ := by dsimp [T]; ring
    linarith [(le_abs_self _).trans hdiff]
  · let G := 1 + (e:ℝ) + ∑ i, Y i ^ 2
    have hG : A ≤ 8 * G := compare_scale e hy₁
    calc
      _ ≤ 4 * T := by linarith
      _ = 4 * K * A^(d+1) := by dsimp [T]; ring
      _ ≤ 4 * K * (8 * G)^(d+1) := by gcongr
      _ = 4 * K * 8^(d+1) * G^(d+1) := by rw [mul_pow]; ring
      _ ≤ scale M (d+1) e Y := mul_le_mul_of_nonneg_right hM (by dsimp [G]; positivity)

theorem scale_one {M : ℕ} (hM : 1 ≤ (M:ℝ)) (b e : ℕ) (X : ι → ℝ) :
    1 ≤ scale M b e X := by
  apply one_le_mul_of_one_le_of_one_le hM
  exact one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem scale_good (M b : ℕ) : Good (scale (ι := ι) M b) := by
  have hs : Good (fun _ (X : ι → ℝ) => ∑ i, X i ^ 2) :=
    Good.sum (F := fun i _ (X : ι → ℝ) => X i ^ 2) Finset.univ
      (fun i _ => (Good.coord i).pow 2)
  have h1 : Good (fun _ (_ : ι → ℝ) => 1) := ⟨.one, fun _ => .one⟩
  exact (Good.natCast M).mul (((h1.add Good.param).add hs).pow b)

end Rates.Encoding
