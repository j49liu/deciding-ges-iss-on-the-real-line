import Mathlib

/-! Fixed sine expressions in an integer parameter and finitely many real variables. -/

namespace Scalar

inductive SineRing {ι : Type} : (ℕ → (ι → ℝ) → ℝ) → Prop where
  | const (k : ℤ) : SineRing (fun _ _ => (k : ℝ))
  | param : SineRing (fun e _ => (e : ℝ))
  | coord (i : ι) : SineRing (fun _ x => x i)
  | add {f g} (hf : SineRing f) (hg : SineRing g) : SineRing (fun e x => f e x + g e x)
  | mul {f g} (hf : SineRing f) (hg : SineRing g) : SineRing (fun e x => f e x * g e x)
  | sin {f} (hf : SineRing f) : SineRing (fun e x => Real.sin (f e x))

namespace SineRing
variable {ι κ : Type} {f g : ℕ → (ι → ℝ) → ℝ}

theorem zero : SineRing (fun _ (_ : ι → ℝ) => 0) := by simpa using const (ι := ι) 0
theorem one : SineRing (fun _ (_ : ι → ℝ) => 1) := by simpa using const (ι := ι) 1
theorem natCast (n : ℕ) : SineRing (fun _ (_ : ι → ℝ) => (n : ℝ)) := by
  simpa using const (ι := ι) n
theorem neg (hf : SineRing f) : SineRing (fun e x => -f e x) := by
  simpa using (const (-1)).mul hf
theorem sub (hf : SineRing f) (hg : SineRing g) : SineRing (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem pow (hf : SineRing f) (n : ℕ) : SineRing (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using (one (ι := ι))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {α : Type} (s : Finset α) {F : α → ℕ → (ι → ℝ) → ℝ}
    (h : ∀ i ∈ s, SineRing (F i)) : SineRing (fun e x => ∑ i ∈ s, F i e x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (ι := ι))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem prod {α : Type} (s : Finset α) {F : α → ℕ → (ι → ℝ) → ℝ}
    (h : ∀ i ∈ s, SineRing (F i)) : SineRing (fun e x => ∏ i ∈ s, F i e x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one (ι := ι))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem subst {g : ι → ℕ → (κ → ℝ) → ℝ} (hf : SineRing f) (hg : ∀ i, SineRing (g i)) :
    SineRing (fun e x => f e (fun i => g i e x)) := by
  induction hf with
  | const k => exact const k
  | param => exact param
  | coord i => exact hg i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin

theorem analytic [Fintype ι] (hf : SineRing f) (e : ℕ) :
    AnalyticOnNhd ℝ (f e) Set.univ := by
  intro x _
  induction hf with
  | const | param => exact analyticAt_const
  | coord i => exact (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt x
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact Real.analyticAt_sin.comp ih

end SineRing
end Scalar
