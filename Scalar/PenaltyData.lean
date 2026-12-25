import Mathlib

/-!
# Penalties for encoding integer witnesses

The interface separates the arithmetic construction of the penalty from the
one-variable curve argument in Section 5.
-/

namespace Scalar

open Real

/-- A penalty detects witnesses through a bounded sublevel set whenever the
section of the encoded relation is finite. The distinguished coordinate
prevents the curve from remaining in the sublevel set. -/
structure PenaltyData {ι : Type} [Fintype ι] (U : ℕ → ℕ → Prop) (zidx : ι) where
  H : ℕ → (ι → ℝ) → ℝ
  hnonneg : ∀ e X, 0 ≤ H e X
  hzero : ∀ e X, X zidx = 0 → 1 < H e X
  hempty : ∀ e, (∀ n, ¬U e n) → ∀ X, 1 < H e X
  hfinite : ∀ e, (Set.Finite {n | U e n}) → ∃ B : ℝ, ∀ X, H e X ≤ 1 → ‖X‖ ≤ B
  hlarge : ∀ e n, U e n → ∃ X, H e X ≤ 1/4 ∧ π * max 1 (n : ℝ) ≤ ‖X‖ ^ 2
  hana : ∀ e X, AnalyticAt ℝ (H e) X
  hbound : ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (e : ℕ) (X Y : ι → ℝ),
    |H e X - H e Y| ≤ C * (1 + e + ‖X‖ + ‖Y‖)^d * ‖X-Y‖

end Scalar
