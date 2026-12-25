import Rates.StandardOracle
import Rates.Degree
import Rates.Extract

/-! The oracle characterizations stated with Mathlib's ComputableIn. -/
namespace Rates

theorem Realizes.iff_computableIn {A : ℕ → ℕ → Prop} {g : ℕ → ℝ → ℝ}
    (h : Realizes A g) (e : ℕ) (X : ℕ → ℕ) :
    ComputesGain (fun _ : Unit => X) (fun _ => g e) ↔
      ComputableIn {(X : ℕ →. ℕ)} (bit (A e)) :=
  (h.iff_oracle e X).trans algorithm_iff

theorem extract_computableIn_iff {D : Property} (hd : ∀ f, Promises f → D f) (X : ℕ → ℕ) :
    Extracts (fun _ : Unit => X) D ↔
      ComputableIn {(X : ℕ →. ℕ)} (bit Scalar.Machine.Predicate) :=
  (extract_iff hd).trans algorithm_iff

end Rates
