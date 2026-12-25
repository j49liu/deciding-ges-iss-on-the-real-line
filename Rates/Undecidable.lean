import Rates.Separation
import Rates.ClassifyRate
import Rates.ClassifyGains
import Rates.Forward

/-! Undecidability on the specified promises, even for programs allowed
to diverge on every input outside the promise. -/

namespace Rates

def UndecidableOn (D P : Property) : Prop :=
  ¬ Scalar.Solves (fun a => Domain a ∧ D a.eval) (fun a => P a.eval)

theorem Complete.undecidable {C D P} (h : Complete C D P) (hc : HasUndecidable C) :
    UndecidableOn D P := h.lower.hard.no_decider hc

theorem ges_undecidable : UndecidableOn Promises GES :=
  ges_complete.undecidable .sigmaTwo

theorem rate_one_undecidable : UndecidableOn Promises RateOne :=
  rate_one_complete.undecidable .sigmaTwo

theorem prefactor_one_undecidable : UndecidableOn Promises PrefactorOne :=
  prefactor_one_complete.undecidable .sigmaTwo

theorem verification_undecidable (K : Scalar.Numeric.QCode) (hK : 1 ≤ Scalar.Numeric.val K) :
    UndecidableOn (fun f => Promises f ∧ RateOne f ∧ LinearGain f)
      (fun f => Estimate f (Scalar.Numeric.val K) 1) :=
  (verify_complete K hK).undecidable .piOne

theorem forward_undecidable : UndecidableOn OutwardPromises ForwardComplete :=
  forward_complete.undecidable .piTwo

theorem iss_undecidable {K : ℝ} (hK : 1 < K) : UndecidableOn (Nominal K) ISS :=
  (iss_complete hK).undecidable .piThree

theorem linear_gain_undecidable {K : ℝ} (hK : 1 < K) :
    UndecidableOn (Quadratic K 2 4) LinearGain :=
  (linear_complete hK).undecidable .sigmaTwo

theorem computable_gain_undecidable {K : ℝ} (hK : 1 < K) :
    UndecidableOn (fun f => Nominal K f ∧ ISS f) ComputableGain :=
  (computable_gain_complete hK).undecidable .sigmaThree

/-- Strictly higher arithmetical complexity for ISS even when a
nominal estimate is supplied. -/
theorem iss_not_sigmaTwo {K : ℝ} (hK : 1 < K) :
    ¬∃ q, Scalar.SigmaTwo q ∧ ∀ a : Scalar.Expr, Domain a → Nominal K a.eval →
      (q a.code ↔ ISS a.eval) :=
  (iss_complete hK).lower.hard.no_sigmaTwo

end Rates
