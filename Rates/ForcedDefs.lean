import Rates.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scalar equations with additive bounded inputs

All times and all gain arguments are nonnegative. Inputs are Lebesgue
measurable up to a null set. We quantify over every essential upper
bound U. This includes the essential supremum and avoids choosing
particular pointwise representatives.
-/

noncomputable section
namespace Rates
open MeasureTheory Set Filter

def KInf (γ : ℝ → ℝ) : Prop :=
  γ 0 = 0 ∧ ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ Tendsto γ atTop atTop

def KL (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => β p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
  (∀ t : ℝ, 0 ≤ t → β 0 t = 0 ∧ StrictMonoOn (fun r => β r t) (Ici 0)) ∧
  ∀ r : ℝ, 0 < r → StrictAntiOn (β r) (Ici 0) ∧ Tendsto (β r) atTop (nhds 0)

def InputBound (u : ℝ → ℝ) (U : ℝ) : Prop :=
  0 ≤ U ∧ AEStronglyMeasurable u (volume.restrict (Ici 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |u t| ≤ U

def drive (u : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, u s

/-- An integral solution, written using the differentiable part remaining
after subtraction of the input primitive. -/
def ForcedTrajectory (f u : ℝ → ℝ) (x : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun s => y s - drive u s) (f (y t)) (Ici 0) t

def ForcedEstimate (f : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  ∀ u U, InputBound u U → ∀ x,
    (∃ y, ForcedTrajectory f u x y) ∧
    ∀ y, ForcedTrajectory f u x y → ∀ t : ℝ, 0 ≤ t → |y t| ≤ β |x| t + γ U

def Gain (f γ : ℝ → ℝ) : Prop :=
  KInf γ ∧ ∃ β, KL β ∧ ForcedEstimate f β γ

def ISS (f : ℝ → ℝ) : Prop := ∃ γ, Gain f γ

def LinearGain (f : ℝ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ Gain f (fun U => c * U)

theorem Gain.kinf {f γ : ℝ → ℝ} (h : Gain f γ) : KInf γ := h.1

end Rates
