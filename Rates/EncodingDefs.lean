import Rates.Ring

/-! The two-coordinate encoding theorem, in a form that retains the program
bounding every box for an accepted triple. -/

namespace Rates

structure Encodes (U : ℕ → ℕ → ℕ → Prop) (Q : ℕ → ℝ → ℝ) (N : ℝ → ℝ) : Prop where
  q : Restricted Q
  label : Restricted (fun _ => N)
  even : ∀ e x, Q e (-x) = Q e x
  label_even : ∀ x, N (-x) = N x
  one_le : ∀ x, 1 ≤ N x
  small : ∀ e x, |x| ≤ 1 → x^2 < Q e x
  unit : ∀ e x, |x| ≤ 1 → 1 ≤ Q e x
  peaks : ∀ (e : ℕ) (A : ℝ), ∃ y, A ≤ y ∧ 1 ≤ Q e y
  empty : ∀ e, (∀ j n, ¬ U e j n) → ∀ x, x^2 < Q e x
  finite : ∀ e, Set.Finite {p : ℕ × ℕ | U e p.1 p.2} → ∃ B : ℝ, ∀ x, x^2 - B ≤ Q e x
  large : ∀ e j n, U e j n → ∃ r : ℝ, 1 ≤ r ∧ e ≤ r ∧ j ≤ r ∧ n ≤ r ∧
    Q e r = 0 ∧ N r ≤ 40 * (1 + j)
  recover : ∃ b : ℕ × ℕ × ℕ →. ℕ, Partrec b ∧
    (∀ e j n, U e j n → (b (e,j,n)).Dom) ∧
    ∀ e x, Q e x < x^2 → ∃ j n m, U e j n ∧ m ∈ b (e,j,n) ∧
      j ≤ 4 * N x ∧ x^2 ≤ Q e x + (m:ℝ)^2

end Rates
