import Scalar.Entire
import Scalar.PenaltyGrowth

/-! Fixed polynomials in the integer parameter, the real argument and the two
families of sine generators from Section 1. -/

noncomputable section
namespace Rates

inductive Restricted : (ℕ → ℝ → ℝ) → Prop where
  | const (z : ℤ) : Restricted (fun _ _ => (z : ℝ))
  | param : Restricted (fun e _ => (e : ℝ))
  | time : Restricted (fun _ x => x)
  | sin (j : ℕ) (h : 0 < j) : Restricted (fun _ x => Real.sin (x^j))
  | nested (j : ℕ) (h : 0 < j) : Restricted (fun _ x => Real.sin (x * Real.sin (x^j)))
  | add {f g} (hf : Restricted f) (hg : Restricted g) : Restricted (fun e x => f e x + g e x)
  | mul {f g} (hf : Restricted f) (hg : Restricted g) : Restricted (fun e x => f e x * g e x)

namespace Restricted
variable {f g : ℕ → ℝ → ℝ}

open Scalar
theorem sineRing (h : Restricted f) :
    SineRing (fun e (x : Unit → ℝ) => f e (x ())) := by
  induction h with
  | const z => exact .const z
  | param => exact .param
  | time => exact .coord ()
  | sin j _ => exact ((SineRing.coord ()).pow j).sin
  | nested j _ => exact ((SineRing.coord ()).mul ((SineRing.coord ()).pow j).sin).sin
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem zero : Restricted (fun _ _ => 0) := by simpa using const 0
theorem one : Restricted (fun _ _ => 1) := by simpa using const 1
theorem natCast (n : ℕ) : Restricted (fun _ _ => (n : ℝ)) := by
  simpa using const n
theorem neg (hf : Restricted f) : Restricted (fun e x => -f e x) := by
  simpa using (const (-1)).mul hf
theorem sub (hf : Restricted f) (hg : Restricted g) : Restricted (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem pow (hf : Restricted f) (n : ℕ) : Restricted (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using (one)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {α : Type} (s : Finset α) {F : α → ℕ → ℝ → ℝ}
    (h : ∀ i ∈ s, Restricted (F i)) : Restricted (fun e x => ∑ i ∈ s, F i e x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem prod {α : Type} (s : Finset α) {F : α → ℕ → ℝ → ℝ}
    (h : ∀ i ∈ s, Restricted (F i)) : Restricted (fun e x => ∏ i ∈ s, F i e x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end Restricted
open Scalar
open Real
private inductive Jet : (ℕ → ℝ → ℝ) → Prop
  | const (c : ℝ) : Jet (fun _ _ => c)
  | time : Jet (fun _ t => t)
  | par : Jet (fun e _ => e)
  | add {f g} (h : Jet f) (k : Jet g) : Jet (fun e t => f e t + g e t)
  | mul {f g} (h : Jet f) (k : Jet g) : Jet (fun e t => f e t * g e t)
  | sin {f} (h : Jet f) : Jet (fun e t => sin (f e t))
  | cos {f} (h : Jet f) : Jet (fun e t => cos (f e t))

namespace Jet
variable {f : ℕ → ℝ → ℝ}

private theorem of_ring {Q : ℕ → (Unit → ℝ) → ℝ} (h : SineRing Q) :
    Jet (fun e t => Q e (fun _ => t)) := by
  induction h with
  | const => exact .const _
  | param => exact .par
  | coord => exact .time
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sin _ i => exact i.sin

private theorem differentiate (h : Jet f) :
    ∃ g, Jet g ∧ ∀ e t, HasDerivAt (f e) (g e t) t := by
  induction h with
  | const c => exact ⟨_,.const 0,fun _ t => hasDerivAt_const t c⟩
  | par => exact ⟨_,.const 0,fun e t => hasDerivAt_const t _⟩
  | time => exact ⟨_,.const 1,fun e t => hasDerivAt_id' t⟩
  | add _ _ i j =>
    obtain ⟨_,hi,di⟩ := i
    obtain ⟨_,hj,dj⟩ := j
    exact ⟨_,hi.add hj,fun e t => (di e t).add (dj e t)⟩
  | mul hf hg i j =>
    obtain ⟨_,hi,di⟩ := i
    obtain ⟨_,hj,dj⟩ := j
    exact ⟨_,(hi.mul hg).add (hf.mul hj),fun e t => (di e t).mul (dj e t)⟩
  | sin hf i =>
    obtain ⟨_,hi,di⟩ := i
    exact ⟨_,hf.cos.mul hi,fun e t => (di e t).sin⟩
  | cos hf i =>
    obtain ⟨_,hi,di⟩ := i
    exact ⟨_,((Jet.const (-1)).mul hf.sin).mul hi,fun e t => by simpa using (di e t).cos⟩

private theorem iterate (h : Jet f) (n : ℕ) : Jet (fun e => iteratedDeriv n (f e)) := by
  induction n generalizing f with
  | zero => simpa
  | succ n ih =>
    obtain ⟨g,hg,hd⟩ := h.differentiate
    have he : ∀ e, deriv (f e) = g e := fun e => funext fun t => (hd e t).deriv
    simpa only [iteratedDeriv_succ',he] using! ih hg

private theorem estimate (h : Jet f) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ e t, |f e t| ≤ C * (1+e+|t|)^d := by
  induction h with
  | const c =>
    exact ⟨|c|+1,0,by positivity,fun _ _ => by simp⟩
  | time => exact ⟨1,1,one_pos,fun e t => by simp; positivity⟩
  | par =>
    refine ⟨1,1,one_pos,fun e t => ?_⟩
    simp only [pow_one,one_mul,Nat.abs_cast]
    linarith [abs_nonneg t]
  | sin => exact ⟨1,0,one_pos,fun _ _ => by simpa using abs_sin_le_one _⟩
  | cos => exact ⟨1,0,one_pos,fun _ _ => by simpa using abs_cos_le_one _⟩
  | add _ _ i j =>
    obtain ⟨c,k,hc,hi⟩ := i
    obtain ⟨d,l,hd,hj⟩ := j
    refine ⟨c+d,k+l,by positivity,fun e t => ?_⟩
    have h1 : 1 ≤ (1:ℝ)+e+|t| := by linarith [abs_nonneg t,Nat.cast_nonneg (α := ℝ) e]
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((hi e t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hc.le))
      ((hj e t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hd.le)))
  | mul _ _ i j =>
    obtain ⟨c,k,hc,hi⟩ := i
    obtain ⟨d,l,hd,hj⟩ := j
    refine ⟨c*d,k+l,by positivity,fun e t => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (hi e t) (hj e t) (abs_nonneg _) (by positivity)
end Jet

namespace Restricted
variable {f : ℕ → ℝ → ℝ}
theorem derivative_bound (h : Restricted f) (n : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ e t, |iteratedDeriv n (f e) t| ≤ C * (1+e+|t|)^d :=
  ((Jet.of_ring h.sineRing).iterate n).estimate

end Restricted
end Rates
