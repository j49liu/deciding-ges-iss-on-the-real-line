import Rates.Language
import Rates.FastFields

/-! # Effective choices of the origin test and the sine coefficient -/
namespace Rates
open Scalar Scalar.Numeric Real

def origin : Expr.Ops QCode :=
  ⟨natQ,natQ 0, addQ,subQ,mulQ,fun _ _ => natQ 0,fun _ => natQ 0,fun _ => natQ 0⟩

theorem origin_pr : Primrec origin.run :=
  Expr.Ops.run_primrec ⟨natQ_pr,addQ_pr,subQ_pr,mulQ_pr,(Primrec.const _).to₂,.const _,.const _⟩

theorem origin_exact {a : Expr} (h : Formula a) : val (origin.run a.code) = a.eval 0 := by
  rw [Expr.Ops.run_code]
  induction h with
  | nat n => simp [Expr.fold,origin,Expr.eval]
  | var => simp [Expr.fold,origin,Expr.eval]
  | sine j hj => simp [Expr.fold,origin,Expr.eval,(xp_spec j).2,zero_pow hj.ne']
  | nested j _ => simp [Expr.fold,origin,Expr.eval]
  | add _ _ hi hj | sub _ _ hi hj | mul _ _ hi hj =>
    simp [Expr.fold,Expr.eval,origin] at hi hj ⊢
    simp [hi,hj]

theorem origin_decidable : ∃ P, PrimrecPred P ∧ ∀ a : Expr, Formula a →
    (P a.code ↔ a.eval 0 = 0) := by
  have hp := (ltQ_pr.comp origin_pr (.const (natQ 0))).not.and
    (ltQ_pr.comp (.const (natQ 0)) origin_pr).not
  exact ⟨_,hp,fun a ha => by simp [ltQ_iff,origin_exact ha,le_antisymm_iff,and_comm]⟩

def cutoff (K : QCode) := 32 + 2*K.1
theorem cutoff_pr : Primrec cutoff :=
  Primrec.nat_add.comp (.const 32) (Primrec.nat_mul.comp (.const 2) .fst)

theorem cutoff_spec (K : QCode) (h : 1 < val K) :
    32 ≤ cutoff K ∧ 2 / log (val K) ≤ cutoff K := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hk := zero_lt_one.trans h
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hk)
  rw [log_inv] at hu
  have hg : 1 ≤ (K.1 : ℝ)*(1-(val K)⁻¹) := by
    have hn := h
    rw [val,lt_div_iff₀ (by positivity),one_mul,lt_sub_iff_add_lt] at hn
    have hh : K.2.2 + 1 + K.2.1 < K.1 := by exact_mod_cast hn
    have h1 : (K.2.2:ℝ) + 1 + K.2.1 + 1 ≤ K.1 := by exact_mod_cast hh
    have h2 : 1 ≤ (K.1:ℝ) - K.2.1 - (K.2.2+1) := by linarith
    have h3 : 0 < (K.1:ℝ)-K.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) K.2.2]
    rw [val,inv_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K.1),
      Nat.cast_nonneg (α := ℝ) K.2.1]
  rw [div_le_iff₀ (log_pos h),cutoff]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show 1-(val K)⁻¹ ≤ log (val K) by linarith)
    (Nat.cast_nonneg (α := ℝ) K.1),log_pos h]

theorem effective_transit (K : QCode) (h : 1 < val K) {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    {D : ℝ → ℝ} (hc : Continuous D) (hp : ∀ x : ℝ, 0 < x → 0 < D x)
    (hb : ∀ x : ℝ, 0 < x →
      (1+x^2)*(1-x^2*sin (x^m)^(4*a))^2 + 2*(cutoff K : ℝ)^2*sin (x^m)^2 ≤ D x)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (∫ x in r..s, (x*D x)⁻¹) ≤ log (s/r)+log (val K) := by
  obtain ⟨h1,h2⟩ := cutoff_spec K h
  have h3 : 32 ≤ (cutoff K : ℝ) := by exact_mod_cast h1
  have h4 : 2 / (cutoff K : ℝ) ≤ log (val K) := by
    rw [div_le_iff₀ (log_pos h), mul_comm] at h2
    exact (div_le_iff₀ (by linarith)).mpr h2
  exact (Fast.transit (R := cutoff K) (C := 2*(cutoff K:ℝ)^2) (by linarith)
    le_rfl hm ha (by nlinarith) hc.continuousOn hp hb hr hrs).trans (add_le_add le_rfl h4)

end Rates
