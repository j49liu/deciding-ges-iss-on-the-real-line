import Scalar.AnalyticRational
import Rates.Tail

/-!
# Finite rational evaluation of the interpolated gain

The two lists provide initial segments of the small-input thresholds
and the tail modulus. All arithmetic uses signed rational codes.
-/

namespace Rates
open Scalar.Numeric

def GainData (f : ℝ → ℝ) (B : ℕ → ℕ) (d : ℕ → QCode) : Prop :=
  ∀ i : ℕ, 0 < val (d i) ∧ val (d i) ≤ 1 / (2:ℝ)^i ∧
    ∀ x : ℝ, (1+(B 2:ℝ)) / 2^i ≤ |x| → |x| ≤ 1+(B 2:ℝ) → 2 * val (d i) ≤ |f x|

namespace GainPolygon

abbrev Data := QCode × List QCode × List ℕ

def satQ (q : QCode) : QCode :=
  if ltQ q (natQ 0) then natQ 0 else if ltQ (natQ 1) q then natQ 1 else q

def dAt (a : Data) (i : ℕ) := a.2.1[i]?.getD (natQ 0)
def bAt (a : Data) (i : ℕ) := a.2.2[i]?.getD 0

def weightQ (a : Data) (i : ℕ) :=
  mulQ (natQ (1 + bAt a 2)) (invQ (natQ (2^i)))

def smallQ (a : Data) (i : ℕ) :=
  mulQ (weightQ a i) (satQ (mulQ a.1 (invQ (dAt a (i+1)))))

def largeQ (a : Data) (i : ℕ) :=
  mulQ (natQ (bAt a (2*i+4))) (satQ (subQ a.1 (natQ i)))

def sumQ (g : ℕ → QCode) (n : ℕ) : QCode :=
  Nat.rec (natQ 0) (fun i r => addQ r (g i)) n

theorem sumQ_val (g : ℕ → QCode) (n : ℕ) :
    val (sumQ g n) = ∑ i ∈ Finset.range n, val (g i) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    change val (addQ (sumQ g n) _) = _
    rw [add_val, ih, Finset.sum_range_succ]

theorem pow2_pr : Primrec (fun i : ℕ => 2^i : ℕ → ℕ) := by
  have h : Primrec₂ (fun _ i : ℕ => (2:ℕ)^i) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ => (1:ℕ)) (.const _)
      (g := fun _ p => p.2 * 2) (Primrec.nat_mul.comp₂ (Primrec.snd.comp₂ .right)
        (.const _))).of_eq
    intro _ i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, ← ih]
  exact h.comp (.const 0) .id

theorem sumQ_pr {g : Data → ℕ → QCode} (hg : Primrec₂ g) :
    Primrec₂ (fun a n => sumQ (g a) n) :=
  Primrec.nat_rec (f := fun _ : Data => natQ 0) (.const _) (g := fun a p => addQ p.2 (g a p.1))
    (addQ_pr.comp₂ (Primrec.snd.comp₂ .right) (hg.comp₂ .left (Primrec.fst.comp₂ .right)))

theorem satQ_pr : Primrec satQ :=
  Primrec.ite (ltQ_pr.comp .id (.const _)) (.const _)
    (Primrec.ite (ltQ_pr.comp (.const _) .id) (.const _) .id)

theorem dAt_pr : Primrec₂ dAt :=
  Primrec.option_getD.comp₂
    (Primrec.list_getElem?.comp₂ (Primrec.fst.comp₂ (Primrec.snd.comp₂ .left)) .right) (.const _)

theorem bAt_pr : Primrec₂ bAt :=
  Primrec.option_getD.comp₂
    (Primrec.list_getElem?.comp₂ (Primrec.snd.comp₂ (Primrec.snd.comp₂ .left)) .right) (.const _)

theorem weightQ_pr : Primrec₂ weightQ :=
  mulQ_pr.comp₂ (natQ_pr.comp₂ (Primrec.nat_add.comp₂ (.const _) (bAt_pr.comp₂ .left (.const _))))
    (invQ_pr.comp₂ (natQ_pr.comp₂ (pow2_pr.comp₂ .right)))

theorem smallQ_pr : Primrec₂ smallQ :=
  mulQ_pr.comp₂ weightQ_pr (satQ_pr.comp₂
    (mulQ_pr.comp₂ (Primrec.fst.comp₂ .left) (invQ_pr.comp₂
      (dAt_pr.comp₂ .left (Primrec.succ.comp₂ .right)))))

theorem largeQ_pr : Primrec₂ largeQ :=
  mulQ_pr.comp₂ (natQ_pr.comp₂ (bAt_pr.comp₂ .left
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) .right) (.const _))))
    (satQ_pr.comp₂ (subQ_pr.comp₂ (Primrec.fst.comp₂ .left) (natQ_pr.comp₂ .right)))

end GainPolygon

open GainPolygon

def gainEval (a : QCode × List QCode × List ℕ) : QCode :=
  if ltQ (natQ 0) a.1 then
    addQ (addQ a.1 (addQ (sumQ (smallQ a) (a.1.2.2+1))
      (mulQ (natQ 2) (weightQ a (a.1.2.2+1)))))
        (sumQ (largeQ a) a.1.1)
  else natQ 0

theorem gainEval_pr : Primrec gainEval := by
  have hd : Primrec (fun a : Data => a.1.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  exact Primrec.ite (ltQ_pr.comp (.const _) .fst)
    (addQ_pr.comp (addQ_pr.comp .fst (addQ_pr.comp
      ((sumQ_pr smallQ_pr).comp .id hd) (mulQ_pr.comp (.const _) (weightQ_pr.comp .id hd))))
      ((sumQ_pr largeQ_pr).comp .id (Primrec.fst.comp .fst))) (.const _)

end Rates
