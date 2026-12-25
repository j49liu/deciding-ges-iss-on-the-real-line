import Rates.Basic

namespace Rates
/-- A modulus for the growth of the restoring force on both tails. -/
def Tail (f : ℝ → ℝ) (B : ℕ → ℕ) :=
  ∀ (M : ℕ) (x : ℝ), (B M:ℝ) ≤ |x| → (M:ℝ) ≤ |f x|

end Rates
