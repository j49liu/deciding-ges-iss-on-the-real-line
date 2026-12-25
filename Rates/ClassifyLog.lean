import Rates.ForcedLog
import Rates.FastLog
import Rates.ClassifyForcing

/-!
# Exponential stability given a common ISS estimate

The arithmetic upper bound applies to every everywhere-defined
logarithmic expression vanishing at zero. For hardness one fixed
family satisfies the same derivative bounds and the same estimate
under all bounded inputs.
-/

noncomputable section
namespace Rates
open Scalar Real Set

def LogExpr.Domain (a : LogExpr) := a.Everywhere ∧ a.eval 0 = 0

theorem LogExpr.Domain.analytic {a : LogExpr} (h : a.Domain) :
    AnalyticOnNhd ℝ a.eval univ :=
  fun x _ => LogExpr.analytic (h.1 x)

theorem LogExpr.Domain.lip {a : LogExpr} (h : a.Domain) : LocallyLipschitz a.eval :=
  h.analytic.contDiff.locallyLipschitz

structure LogPromises (f : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f univ
  odd : Function.Odd f
  slope : HasDerivAt f (-1) 0
  inward : Inward f
  lipschitz : LipschitzWith 1 f
  bounds : ∀ x, -1 ≤ deriv f x ∧ deriv f x < 0
  estimate : ForcedEstimate f (fun r t => r * exp (-t/(2*(1+√r)))) (fun U => 4*U + 4*U^2)

theorem LogPromises.gain {f} (h : LogPromises f) :
    Gain f (fun U => 4*U + 4*U^2) :=
  ⟨DoubleLog.gamma_KInf, _, DoubleLog.beta_KL, h.estimate⟩

theorem log_hard :
    ∃ a : ℕ → LogExpr, Primrec (fun e => (a e).code) ∧
      (∀ e, (a e).Domain ∧ LogPromises (a e).eval) ∧
      ∀ p, SigmaTwo p → ∃ u : ℕ → ℕ, Primrec u ∧ ∀ e, p e ↔ GES (a (u e)).eval := by
  obtain ⟨Q,N,h⟩ := encode_relation Universal.w_enumerable
  obtain ⟨g,hg,he⟩ := h.log_family
  obtain ⟨a,ha,hs⟩ := hg.logarithmic.codes
  refine ⟨a,ha,fun e => ?_,fun p hp => ?_⟩
  · refine ⟨⟨(hs e).1, by rw [(hs e).2]; exact hg.zero e⟩,?_⟩
    rw [(hs e).2]
    exact ⟨hg.logarithmic.analytic e,hg.odd e,hg.slope e,hg.inward e,hg.lipschitz e,
      hg.bounds e,hg.forced e⟩
  · obtain ⟨u,hu,hh⟩ := Universal.reduce_pairs hp
    exact ⟨u,hu,fun e => by rw [(hs _).2,he,hh]⟩

/-- Theorem on deciding GES under a global Lipschitz bound and a given
ISS estimate. The same family works for all second-level source sets. -/
theorem log_complete :
    (∃ p, SigmaTwo p ∧ ∀ a : LogExpr, a.Domain → (p a.code ↔ GES a.eval)) ∧
    (∃ a : ℕ → LogExpr, Primrec (fun e => (a e).code) ∧
      (∀ e, (a e).Domain ∧ LogPromises (a e).eval) ∧
      ∀ p, SigmaTwo p → ∃ u : ℕ → ℕ, Primrec u ∧ ∀ e, p e ↔ GES (a (u e)).eval) := by
  obtain ⟨p,hp,h⟩ := log_upper
  exact ⟨⟨p,hp,fun a ha => h a ha.1 ha.lip ha.2⟩, log_hard⟩

end Rates
