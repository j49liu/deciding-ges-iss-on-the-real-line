import Rates.Encoding.Lattice
import Scalar.CurveApprox

/-! Encode the two coordinates and each auxiliary witness by separate blocks
of four squares. Homogenization removes all occurrences of π from the expressions. -/

noncomputable section
namespace Rates.Encoding
open Real Scalar

/-- Expressions with polynomial growth estimates in ambient space and only
the permitted sine generators along a curve of harmonics. -/
structure Good {ι : Type} (f : ℕ → (ι → ℝ) → ℝ) : Prop where
  ring : SineRing f
  curve : ∀ k : ι → ℕ, Restricted fun e t => f e (fun i => harmonic (k i) t)

namespace Good
variable {ι : Type} {f g : ℕ → (ι → ℝ) → ℝ}

theorem const (z : ℤ) : Good (fun _ (_ : ι → ℝ) => (z : ℝ)) :=
  ⟨.const z, fun _ => .const z⟩
theorem natCast (n : ℕ) : Good (fun _ (_ : ι → ℝ) => (n : ℝ)) :=
  ⟨.natCast n, fun _ => .natCast n⟩
theorem param : Good (fun e (_ : ι → ℝ) => (e : ℝ)) := ⟨.param, fun _ => .param⟩
theorem coord (i : ι) : Good (fun _ (X : ι → ℝ) => X i) :=
  ⟨.coord i, fun k => Restricted.time.mul (.sin (2*k i+1) (by omega))⟩
theorem sine (i : ι) : Good (fun _ (X : ι → ℝ) => sin (X i)) :=
  ⟨(SineRing.coord i).sin, fun k => .nested (2*k i+1) (by omega)⟩
theorem add (hf : Good f) (hg : Good g) : Good (fun e x => f e x + g e x) :=
  ⟨hf.ring.add hg.ring, fun k => (hf.curve k).add (hg.curve k)⟩
theorem sub (hf : Good f) (hg : Good g) : Good (fun e x => f e x - g e x) :=
  ⟨hf.ring.sub hg.ring, fun k => (hf.curve k).sub (hg.curve k)⟩
theorem mul (hf : Good f) (hg : Good g) : Good (fun e x => f e x * g e x) :=
  ⟨hf.ring.mul hg.ring, fun k => (hf.curve k).mul (hg.curve k)⟩
theorem pow (hf : Good f) (n : ℕ) : Good (fun e x => f e x^n) :=
  ⟨hf.ring.pow n, fun k => (hf.curve k).pow n⟩
theorem sum {α : Type} (s : Finset α) {F : α → ℕ → (ι → ℝ) → ℝ}
    (h : ∀ i ∈ s, Good (F i)) : Good (fun e x => ∑ i ∈ s, F i e x) :=
  ⟨SineRing.sum (F := F) s (fun i hi => (h i hi).ring),
   fun k => Restricted.sum (F := fun i e t => F i e (fun a => harmonic (k a) t)) s
     (fun i hi => (h i hi).curve k)⟩
end Good

abbrev Slot (m : ℕ) := Option (Option (Fin m))
abbrev Index (m : ℕ) := Slot m × Fin 4
abbrev Ambient (m : ℕ) := Option (Index m) → ℝ
abbrev Poly (m : ℕ) := MvPolynomial (Fin 3 ⊕ Fin m) ℤ

variable {m : ℕ}

def val (P : Poly m) (e j n : ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (![e,j,n] i : ℤ)) (fun i => (w i : ℤ))) P

def block (k : Index m → ℤ) (i : Slot m) : ℕ :=
  ∑ a : Fin 4, (k (i,a)).natAbs ^ 2

def squares (X : Ambient m) (i : Slot m) : ℝ :=
  ∑ a : Fin 4, X (some (i,a))^2

def label (X : Ambient m) : ℝ := 1 + squares X none

def residual (P : Poly m) (e : ℕ) (k : Index m → ℤ) : ℤ :=
  val P e (block k none) (block k (some none)) (fun i => block k (some (some i)))

theorem block_surjective (w : Slot m → ℕ) : ∃ k : Index m → ℤ, block k = w := by
  choose a b c d h using fun i => Nat.sum_four_squares (w i)
  refine ⟨fun p => (![a p.1,b p.1,c p.1,d p.1] p.2 : ℤ), ?_⟩
  ext i
  simp [block, Fin.sum_univ_succ, ← add_assoc, h]

theorem squares_good (i : Slot m) : Good (fun _ (X : Ambient m) => squares X i) :=
  Good.sum (F := fun a _ (X : Ambient m) => X (some (i,a))^2) Finset.univ
    (fun _ _ => (Good.coord _).pow 2)

theorem squares_lattice (k : Index m → ℤ) (i : Slot m) :
    squares (lattice k) i = π^2 * (block k i : ℝ) := by
  simp [squares, lattice, block, mul_pow, Finset.mul_sum]

variable {ι σ : Type}

private theorem homogenize {v : ℕ → (ι → ℤ) → σ → ℤ}
    (hv : ∀ i, ∃ F : ℕ → (Option ι → ℝ) → ℝ, Good F ∧
      ∀ e k, F e (lattice k) = π ^ 2 * (v e k i : ℝ))
    (P : MvPolynomial σ ℤ) :
    ∃ (a : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ), Good F ∧
      ∀ e k, F e (lattice k) = π ^ a * (MvPolynomial.eval (v e k) P : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,_,Good.const c,?_⟩
    intro e k
    simp
  | add P Q hP hQ =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨b,G,hG,hg⟩ := hQ
    refine ⟨a+b,_,(hF.mul ((Good.coord none).pow b)).add
      (hG.mul ((Good.coord none).pow a)),?_⟩
    intro e k
    rw [hf,hg,map_add,Int.cast_add,pow_add,lattice]
    ring
  | mul_X P i hP =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨G,hG,hg⟩ := hv i
    refine ⟨a+2,_,hF.mul hG,?_⟩
    intro e k
    rw [hf,hg,map_mul,MvPolynomial.eval_X,Int.cast_mul,pow_add]
    ring

theorem homogenized_residual (P : Poly m) :
    ∃ (a : ℕ) (F : ℕ → Ambient m → ℝ), Good F ∧
      ∀ e k, F e (lattice k) = π ^ a * (residual P e k : ℝ) := by
  let v (e : ℕ) (k : Index m → ℤ) : Fin 3 ⊕ Fin m → ℤ :=
    Sum.elim (fun i => (![e,block k none,block k (some none)] i : ℤ))
      (fun j => (block k (some (some j)) : ℤ))
  apply homogenize (v := v) _ P
  intro i
  cases i with
  | inl i =>
    fin_cases i
    · refine ⟨_, ((Good.coord none).pow 2).mul Good.param, ?_⟩
      intro e k
      simp [v,lattice]
    · refine ⟨_, squares_good none, ?_⟩
      intro e k
      simp [v,squares_lattice]
    · refine ⟨_, squares_good (some none), ?_⟩
      intro e k
      simp [v,squares_lattice]
  | inr j =>
    refine ⟨_, squares_good (some (some j)), ?_⟩
    intro e k
    simp [v,squares_lattice]

end Rates.Encoding
