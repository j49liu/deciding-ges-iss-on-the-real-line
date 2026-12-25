import Scalar.AnalyticCode
/-!
# Interface for certified evaluation

The implementing
lemmas will exhibit these operations on expression codes.
-/
namespace Scalar.Numeric
abbrev QCode := ℕ × ℕ × ℕ
noncomputable def val (q : QCode) : ℝ := ((q.1 : ℝ) - q.2.1) / (q.2.2 + 1)

/-- Positive and negative answers are certified at finite stages. -/
structure SignTests where
  pos : ℕ → QCode → ℕ → Prop
  neg : ℕ → QCode → ℕ → Prop
  primPos : PrimrecPred fun p : ℕ × QCode × ℕ ↦ pos p.1 p.2.1 p.2.2
  primNeg : PrimrecPred fun p : ℕ × QCode × ℕ ↦ neg p.1 p.2.1 p.2.2
  pos_iff : ∀ a : Expr, ∀ q : QCode, (∃ n, pos a.code q n) ↔ a.Defined (val q) ∧ 0 < a.eval (val q)
  neg_iff : ∀ a : Expr, ∀ q : QCode, (∃ n, neg a.code q n) ↔ a.Defined (val q) ∧ a.eval (val q) < 0

end Scalar.Numeric
