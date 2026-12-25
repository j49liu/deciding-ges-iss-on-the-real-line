import Scalar.Phase

/-! # Stability and rate predicates on the real line -/
namespace Rates

def Estimate (f : ℝ → ℝ) (K c : ℝ) : Prop :=
  (∀ x, ∃ γ, Scalar.Trajectory f x γ) ∧
    ∀ x γ, Scalar.Trajectory f x γ → ∀ t : ℝ, 0 ≤ t → |γ t| ≤ K * Real.exp (-c * t) * |x|

def GES (f : ℝ → ℝ) : Prop := ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ Estimate f K c

def Inward (f : ℝ → ℝ) : Prop := ∀ x, x ≠ 0 → x * f x < 0

def ProperForce (f : ℝ → ℝ) : Prop :=
  ∀ M : ℕ, ∃ R : ℕ, ∀ x : ℝ, (R:ℝ) ≤ |x| → (M:ℝ) ≤ |f x|

def Sector (f : ℝ → ℝ) (c : ℝ) : Prop := ∀ x, -c * x * f x ≥ x^2

end Rates
