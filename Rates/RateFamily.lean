import Rates.Language
import Rates.Encoding
import Rates.Universal
import Scalar.RecurrenceSearch

/-! An effective bound on every accepted label in terms of *any*
valid exponential estimate. -/

noncomputable section
namespace Rates
open Scalar.Numeric Real

def PrefactorOne (f : ℝ → ℝ) := ∃ c : ℝ, 0 < c ∧ Estimate f 1 c
def RateOne (f : ℝ → ℝ) := ∃ K : ℝ, 1 ≤ K ∧ Estimate f K 1

theorem PrefactorOne.ges {f} (h : PrefactorOne f) : GES f := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨1,c,le_rfl,hc,he⟩

theorem RateOne.ges {f} (h : RateOne f) : GES f := by
  obtain ⟨K,hK,he⟩ := h
  exact ⟨K,1,hK,one_pos,he⟩

theorem ges_candidates (f : ℝ → ℝ) :
    GES f ↔ ∃ i : ℕ, Estimate f (val (natQ (i+1))) (val (invQ (natQ (i+1)))) := by
  simp only [nat_val,inv_val,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨K,c,hK,hc,he⟩
    obtain ⟨i,hi⟩ := exists_nat_ge (max K c⁻¹)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
    refine ⟨i,he.weaken (by linarith) (by linarith) ?_⟩
    rw [inv_le_comm₀ (by positivity) hc]
    linarith
  · rintro ⟨i,he⟩
    exact ⟨_,_,by simp,by positivity,he⟩

namespace Rate
open Scalar.Tail.Search

structure Family (W : ℕ → ℕ → Prop) where
  F : ℕ → ℝ → ℝ
  A : ℝ
  pos : 0 < A
  res : Restricted F
  claims : ∀ e, F e 0 = 0 ∧ Promises (F e)
  empty : ∀ e, (∀ n, ¬W e n) → Estimate (F e) 1 1
  finite : ∀ e, Set.Finite {n | W e n} → PrefactorOne (F e) ∧ RateOne (F e)
  bound : ∀ e n, W e n → ∀ K c : ℝ, 1 ≤ K → 0 < c → Estimate (F e) K c →
    (n:ℝ) ≤ A * (1+K) * c⁻¹

theorem family {W : ℕ → ℕ → Prop} (hW : Scalar.Enumerable W) : Nonempty (Family W) := by
  have hi : PrimrecPred (fun z : ℕ × ℕ × ℕ => z.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)
  have hu : REPred (fun z : ℕ × ℕ × ℕ => z.2.1 = 0 ∧ W z.1 z.2.2) :=
    both hi.computablePred.to_re (pre (show REPred (fun z : ℕ × ℕ => W z.1 z.2) from hW)
      (Primrec.fst.pair (Primrec.snd.comp .snd)))
  obtain ⟨Q,N,h⟩ := encode_relation (U := fun e j n => j=0 ∧ W e n) hu
  obtain ⟨m,A,_,hA,hs⟩ := Slow.slow_time h
  refine ⟨⟨Slow.field Q m,A,hA,Slow.field_res h.q m,?_,?_,?_,?_⟩⟩
  · exact fun e => ⟨by simp [Slow.field],Slow.odd h m e,Slow.slope h.q m e,Slow.inward _ _ _⟩
  · intro e he
    apply Slow.estimate_one h.q
    intro x
    apply one_le_pow₀
    apply Slow.base_one
    rcases le_total |x| 1 with hx|hx
    · exact h.unit _ _ hx
    · have hh := h.empty e (fun _ n hh => he n hh.2) x
      nlinarith [sq_abs x]
  · intro e hf
    exact Slow.finite_estimate h (((Set.finite_singleton 0).prod hf).subset (fun _ h => h)) m
  · intro e n hn K c hK hc he
    obtain ⟨a,b,ha,_,hab,hba,hT⟩ := hs e 0 n ⟨rfl,hn⟩
    have h₁ := zero_lt_one.trans_le ha
    have h₂ := h₁.trans_le hab
    have h₃ := zero_lt_one.trans_le hK
    have ht := he.time ((Slow.field_res h.q m).locLip e) (by simp [Slow.field])
      h₃ hc _ _ h₁ hab
    have hl : log (b/a) ≤ 1 := by
      linarith [log_le_sub_one_of_pos (div_pos h₂ h₁),(div_le_iff₀ h₁).mpr hba]
    apply hT.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    rw [← div_eq_mul_inv,le_div_iff₀ hc]
    linarith [log_le_sub_one_of_pos h₃]

private theorem val_upper (x : QCode) : val x ≤ (x.1 : ℝ) := by
  unfold val
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) x.2.1, Nat.cast_nonneg (α := ℝ) x.1,
    Nat.cast_nonneg (α := ℝ) x.2.2]

end Rate

theorem halt_estimates :
    ∃ (F : ℕ → ℝ → ℝ) (T : QCode × QCode → ℕ), Restricted F ∧ Primrec T ∧
      (∀ e, F e 0=0 ∧ Promises (F e) ∧ GES (F e)) ∧
      ∀ e n, Scalar.Machine.First e n → ∀ K c : QCode, 1 ≤ val K → 0 < val c →
        Estimate (F e) (val K) (val c) → n ≤ T (K,c) := by
  obtain ⟨D⟩ := Rate.family Scalar.Machine.first_enumerable
  obtain ⟨L,hL⟩ := exists_nat_ge D.A
  let T (p : QCode × QCode) := L * (1 + p.1.1) * (invQ p.2).1
  have ht : Primrec T := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const L) (Primrec.nat_add.comp (.const 1) (Primrec.fst.comp .fst)))
    (Primrec.fst.comp (invQ_pr.comp .snd))
  refine ⟨D.F,T,D.res,ht,fun e => ⟨(D.claims e).1,(D.claims e).2,
    (D.finite e (Scalar.Machine.first_finite e)).1.ges⟩,?_⟩
  intro e n hn K c hK hc he
  have hg := D.bound e n hn _ _ hK hc he
  have h₁ : 0 < val K := zero_lt_one.trans_le hK
  have h₂ : (val c)⁻¹ ≤ ((invQ c).1 : ℝ) := by
    simpa only [inv_val] using Rate.val_upper (invQ c)
  have h₃ := D.pos
  have hh : (n:ℝ) ≤ (T (K,c):ℝ) := by
    apply hg.trans
    dsimp [T]
    push_cast
    gcongr
    exact Rate.val_upper _
  exact_mod_cast hh

end Rates
