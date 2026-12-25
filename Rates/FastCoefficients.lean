import Rates.FastClock

/-! # A rational coefficient for the logarithmic change of argument -/

noncomputable section
namespace Rates.DoubleLog
open Real

def weight (Q : ℕ → ℝ → ℝ) (e : ℕ) (y : ℝ) := 1 + Q e y^2

variable {Q : ℕ → ℝ → ℝ} {c : ℕ → ℝ}

theorem weight_restricted (h : Restricted Q) : Restricted (weight Q) :=
  .add .one (h.pow 2)

theorem weight_one (Q : ℕ → ℝ → ℝ) (e : ℕ) (y : ℝ) : 1 ≤ weight Q e y :=
  le_add_of_nonneg_right (sq_nonneg _)

structure Tuned (Q : ℕ → ℝ → ℝ) (c : ℕ → ℝ) : Prop where
  expr : Logarithmic (fun e _ => c e)
  pos : ∀ e, 0 < c e
  le : ∀ e, c e ≤ 1/8
  bound : ∀ e y, 0 ≤ y → (2*c e)/exp y * |deriv (weight Q e) y| ≤ 1/2

theorem tuned (h : Restricted Q) : ∃ c, Tuned Q c := by
  obtain ⟨A,d,hA,hd⟩ := (weight_restricted h).derivative_bound 1
  simp only [iteratedDeriv_one] at hd
  let M := A * d.factorial * exp 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨B,hB⟩ := exists_nat_ge (8+4*M)
  have h8 : (8:ℝ) ≤ B := by linarith
  have hb : (0:ℝ) < B := by linarith
  let c : ℕ → ℝ := fun e => 1/(B * (1+(e:ℝ))^d)
  refine ⟨c, ?_, fun e => by unfold c; positivity, ?_, ?_⟩
  · exact .div .one ((Logarithmic.natCast B).mul ((Logarithmic.one.add .param).pow d))
      (by intros; positivity)
  · intro e
    apply one_div_le_one_div_of_le (by norm_num)
    exact h8.trans (le_mul_of_one_le_right hb.le (one_le_pow₀
      (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  intro e y hy
  have h1 : (1+(e:ℝ)+|y|)^d ≤ (1+(e:ℝ))^d * (1+y)^d := by
    rw [← mul_pow, abs_of_nonneg hy]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) e]
  have h2 := (div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))).mp
    (pow_div_factorial_le_exp (1+y) (by positivity) d)
  rw [exp_add] at h2
  have h3 : |deriv (weight Q e) y| ≤ M * (1+(e:ℝ))^d * exp y := by
    calc
      _ ≤ A * ((1+(e:ℝ))^d * (1+y)^d) := (hd e y).trans (by gcongr)
      _ ≤ A * ((1+(e:ℝ))^d * (exp 1 * exp y * d.factorial)) := by gcongr
      _ = _ := by unfold M; ring
  calc
    _ ≤ 2*c e / exp y * (M * (1+(e:ℝ))^d * exp y) := by
      exact mul_le_mul_of_nonneg_left h3 (by unfold c; positivity)
    _ = 2*M/B := by unfold c; field_simp
    _ ≤ _ := (div_le_iff₀ hb).mpr (by linarith)

theorem Tuned.variation (h : Tuned Q c) (e : ℕ) (x : ℝ) :
    let y := clock (c e) x
    let X := x * speed (c e) x
    0 ≤ X ∧ 2*X*y ≤ 1/2 ∧ |X * deriv (weight Q e) y| ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := speed_range (h.pos e).le x
  have hy := nonneg (h.pos e).le x
  refine ⟨h0, ?_, ?_⟩
  · have hb := (div_le_div_of_nonneg_right
      (show 2*c e ≤ 1/4 by linarith [h.le e]) (exp_pos (clock (c e) x)).le)
    have hj := mul_le_mul_of_nonneg_right (h1.trans hb) hy
    have hq : 1/4 / exp (clock (c e) x) * clock (c e) x ≤ 1/4 := by
      field_simp
      linarith [add_one_le_exp (clock (c e) x)]
    linarith
  · rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (h.bound e _ hy)

end Rates.DoubleLog
