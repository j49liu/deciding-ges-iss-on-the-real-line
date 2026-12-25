import Rates.Encoding.Polynomial

/-! A weighted sum of squared residuals. Values at most one force an exact
integer witness within half a unit of the input in the sup norm. -/

noncomputable section
namespace Rates.Encoding
open Real Scalar
open Scalar.Penalty (weight size weight_lower size_lower int_gap small_at_lattice)

variable {ι : Type} [Fintype ι]

/-- Penalize the polynomial and sine residuals, together with the distance
of the first coordinate from 3, an integer approximation of π. -/
def value (K d : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Option ι → ℝ) : ℝ :=
  (X none - 3)^2 + (weight K d e X * F e X)^2 +
    ∑ i, (weight K d e X * sin (X i))^2

private theorem weight_good (K d : ℕ) : Good (weight (ι := ι) K d) := by
  have hsum : Good (fun _ (X : ι → ℝ) => ∑ i, X i ^ 2) :=
    Good.sum (F := fun i _ (X : ι → ℝ) => X i ^ 2) Finset.univ
      (fun i _ => (Good.coord i).pow 2)
  have hsize : Good (size (ι := ι)) := by
    change Good (fun e (X : ι → ℝ) => 5 + e + 2 * ∑ i, X i ^ 2)
    simpa using ((Good.const 5).add Good.param).add
      ((Good.const 2).mul hsum)
  exact (Good.natCast K).mul (hsize.pow d)

theorem value_good {F : ℕ → (Option ι → ℝ) → ℝ} (hF : Good F) (K d : ℕ) :
    Good (value K d F) := by
  have hw := weight_good (ι := Option ι) K d
  have hf := hF
  have h₀ : Good (fun _ (X : Option ι → ℝ) => X none - 3) := by
    simpa using (Good.coord (ι := Option ι) none).sub (Good.const 3)
  exact ((h₀.pow 2).add ((hw.mul hf).pow 2)).add
    (Good.sum (F := fun i e X => (weight K d e X * sin (X i))^2)
      Finset.univ (fun i _ => (hw.mul (Good.sine i)).pow 2))

variable {K d : ℕ} {F : ℕ → (Option ι → ℝ) → ℝ} {e : ℕ} {X : Option ι → ℝ}

theorem nonneg (K d : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Option ι → ℝ) :
    0 ≤ value K d F e X := by
  unfold value
  positivity

theorem away_zero (h : X none ≤ 1) : 4 ≤ value K d F e X := by
  unfold value
  have ht : 0 ≤ ∑ i, (weight K d e X * sin (X i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [sq_nonneg (weight K d e X * F e X)]

theorem at_witness {k : ι → ℤ} (h : F e (lattice k) = 0) :
    value K d F e (lattice k) ≤ 1/4 := by
  simp only [value, h, sin_lattice, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Finset.sum_const_zero]
  rw [lattice]
  nlinarith [pi_lt_d2, pi_gt_three]

/-- The weighted test bounds both the norm of the original argument and
the residual at an exact lattice point. -/
theorem extract {C : ℝ} (hc : 0 < C) (hl : PolyLip F C d) (hK : 2*C + 4 < (K : ℝ))
    (h : value K d F e X ≤ 1) :
    ∃ k, |F e (lattice k)| < 1 ∧ ‖X - lattice k‖ ≤ 1/2 := by
  let B := weight K d e X
  have hb : 1 ≤ B := weight_lower (by linarith) _ _ _
  have hb' : 0 < B := by linarith
  have hs : 0 ≤ ∑ i, (B * sin (X i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  change (X none - 3)^2 + (B * F e X)^2 + ∑ i, (B * sin (X i))^2 ≤ 1 at h
  have hx : (X none - 3)^2 ≤ 1 := by linarith [sq_nonneg (B * F e X)]
  have hf : (B * F e X)^2 ≤ 1 := by linarith [sq_nonneg (X none - 3)]
  have hi (i : Option ι) : (B * sin (X i))^2 ≤ 1 := by
    have hs' : (B * sin (X i))^2 ≤ ∑ j, (B * sin (X j))^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (B * sin (X j))) (Finset.mem_univ _)
    linarith [sq_nonneg (B * F e X),sq_nonneg (X none - 3)]
  obtain ⟨k,hk⟩ := near_lattice X hb' hx hi
  refine ⟨k,small_at_lattice hc hl (by linarith) hf hk,hk.trans ?_⟩
  have hlower : 4 ≤ B :=
    (show 4 ≤ (K : ℝ) by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (size_lower e X)))
  rw [div_le_iff₀ hb']
  linarith

structure Data {m : ℕ} (P : Poly m) where
  H : ℕ → Ambient m → ℝ
  good : Good H
  nonneg : ∀ e X, 0 ≤ H e X
  near_zero : ∀ e X, X none ≤ 1 → 4 ≤ H e X
  target : ∀ e k, residual P e k = 0 → H e (lattice k) ≤ 1/4
  extract : ∀ e X, H e X ≤ 1 → ∃ k, residual P e k = 0 ∧ ‖X - lattice k‖ ≤ 1/2

theorem penalty {m : ℕ} (P : Poly m) : Nonempty (Data P) := by
  obtain ⟨a,F,hF,hf⟩ := homogenized_residual P
  obtain ⟨C,hc,d,hl⟩ := hF.ring.polynomial_lipschitz
  obtain ⟨K,hK⟩ := exists_nat_gt (2*C + 4)
  refine ⟨⟨value K d F, value_good hF K d, nonneg K d F, fun _ _ h => away_zero h, ?_, ?_⟩⟩
  · intro e k hk
    apply at_witness
    rw [hf, hk, Int.cast_zero, mul_zero]
  · intro e X h
    obtain ⟨k,h₁,h₂⟩ := extract hc hl hK h
    rw [hf] at h₁
    exact ⟨k,int_gap a h₁,h₂⟩

end Rates.Encoding
