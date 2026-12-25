import Scalar.AnalyticNumerics

/-! Rational arithmetic on signed numerator pairs and positive denominators. -/

namespace Scalar.Numeric

def natQ (n : ℕ) : QCode := (n,0,0)
def negQ (a : QCode) : QCode := (a.2.1,a.1,a.2.2)
def absQ (a : QCode) : QCode := if a.1 < a.2.1 then negQ a else a
def addQ (a b : QCode) : QCode :=
  (a.1 * (b.2.2 + 1) + b.1 * (a.2.2 + 1),
   a.2.1 * (b.2.2 + 1) + b.2.1 * (a.2.2 + 1), (a.2.2 + 1) * (b.2.2 + 1) - 1)
def subQ (a b : QCode) : QCode := addQ a (negQ b)
def mulQ (a b : QCode) : QCode :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, (a.2.2 + 1) * (b.2.2 + 1) - 1)
def invQ (a : QCode) : QCode :=
  if a.1 < a.2.1 then (0,a.2.2+1,(a.2.1 - a.1) - 1)
  else if a.2.1 < a.1 then (a.2.2+1,0,(a.1 - a.2.1) - 1) else natQ 0
def ltQ (a b : QCode) : Prop :=
  a.1 * (b.2.2 + 1) + b.2.1 * (a.2.2 + 1) < b.1 * (a.2.2 + 1) + a.2.1 * (b.2.2 + 1)
instance (a b : QCode) : Decidable (ltQ a b) := by unfold ltQ; infer_instance

@[simp] theorem nat_val (n : ℕ) : val (natQ n) = n := by simp [val,natQ]

@[simp] theorem neg_val (a : QCode) : val (negQ a) = -val a := by
  simp [negQ,val,← neg_div,neg_sub]

@[simp] theorem abs_val (a : QCode) : val (absQ a) = |val a| := by
  unfold absQ
  split
  · rename_i h
    rw [neg_val, abs_of_neg]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast h)) (by positivity)
  · rename_i h
    rw [abs_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt h)) (by positivity)

@[simp] theorem add_val (a b : QCode) : val (addQ a b) = val a + val b := by
  unfold val addQ
  simp only [Nat.cast_pred (by positivity : 0 < (a.2.2 + 1) * (b.2.2 + 1)), Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, sub_add_cancel]
  field_simp
  ring

@[simp] theorem sub_val (a b : QCode) : val (subQ a b) = val a - val b := by
  simp [subQ,sub_eq_add_neg]

@[simp] theorem mul_val (a b : QCode) : val (mulQ a b) = val a * val b := by
  unfold val mulQ
  simp only [Nat.cast_pred (by positivity : 0 < (a.2.2 + 1) * (b.2.2 + 1)), Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, sub_add_cancel]
  field_simp
  ring

@[simp] theorem inv_val (a : QCode) : val (invQ a) = (val a)⁻¹ := by
  unfold invQ
  split
  · rename_i h
    simp only [val, Nat.cast_pred (Nat.sub_pos_of_lt h), Nat.cast_sub h.le, inv_div,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_add_cancel,zero_sub]
    rw [neg_div, ← div_neg, neg_sub]
  · split
    · rename_i h
      simp [val, Nat.cast_pred (Nat.sub_pos_of_lt h), Nat.cast_sub h.le, inv_div]
    · rename_i h₁ h₂
      rw [nat_val]
      simp [val, show a.1 = a.2.1 by omega]

theorem ltQ_iff (a b : QCode) : ltQ a b ↔ val a < val b := by
  rw [val,val,div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold ltQ
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro <;> linarith

theorem natQ_pr : Primrec natQ := Primrec.id.pair (.const (0,0))
theorem negQ_pr : Primrec negQ :=
  (Primrec.fst.comp .snd).pair (Primrec.fst.pair (Primrec.snd.comp .snd))
theorem absQ_pr : Primrec absQ :=
  Primrec.ite (Primrec.nat_lt.comp .fst (Primrec.fst.comp .snd)) negQ_pr .id

private theorem p₁ : Primrec (fun p : QCode × QCode ↦ p.1.1) := Primrec.fst.comp .fst
private theorem p₂ : Primrec (fun p : QCode × QCode ↦ p.2.1) := Primrec.fst.comp .snd
private theorem n₁ : Primrec (fun p : QCode × QCode ↦ p.1.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp .fst)
private theorem n₂ : Primrec (fun p : QCode × QCode ↦ p.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp .snd)
private theorem d₁ : Primrec (fun p : QCode × QCode ↦ p.1.2.2 + 1) :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
private theorem d₂ : Primrec (fun p : QCode × QCode ↦ p.2.2.2 + 1) :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
private theorem den : Primrec (fun p : QCode × QCode ↦ (p.1.2.2+1)*(p.2.2.2+1)-1) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp d₁ d₂) (.const _)

theorem addQ_pr : Primrec₂ addQ := by
  open Primrec in
    exact ((nat_add.comp (nat_mul.comp p₁ d₂) (nat_mul.comp p₂ d₁)).pair
      ((nat_add.comp (nat_mul.comp n₁ d₂) (nat_mul.comp n₂ d₁)).pair den)).to₂

theorem subQ_pr : Primrec₂ subQ := addQ_pr.comp₂ .left (negQ_pr.comp₂ .right)

theorem mulQ_pr : Primrec₂ mulQ := by
  open Primrec in
    exact ((nat_add.comp (nat_mul.comp p₁ p₂) (nat_mul.comp n₁ n₂)).pair
      ((nat_add.comp (nat_mul.comp p₁ n₂) (nat_mul.comp n₁ p₂)).pair den)).to₂

theorem ltQ_pr : PrimrecRel ltQ := by
  open Primrec in
    exact nat_lt.comp (nat_add.comp (nat_mul.comp p₁ d₂) (nat_mul.comp n₂ d₁))
      (nat_add.comp (nat_mul.comp p₂ d₁) (nat_mul.comp n₁ d₂))

theorem invQ_pr : Primrec invQ := by
  have p : Primrec (fun a : QCode ↦ a.1) := .fst
  have n : Primrec (fun a : QCode ↦ a.2.1) := Primrec.fst.comp .snd
  have d : Primrec (fun a : QCode ↦ a.2.2+1) := Primrec.succ.comp (Primrec.snd.comp .snd)
  open Primrec in
    exact ite (nat_lt.comp p n)
      ((Primrec.const 0).pair (d.pair (nat_sub.comp (nat_sub.comp n p) (.const 1))))
      (ite (nat_lt.comp n p)
        (d.pair ((Primrec.const 0).pair (nat_sub.comp (nat_sub.comp p n) (.const 1)))) (.const _))

end Scalar.Numeric
