import Rates.FastLogEstimate
import Rates.FastDerivative
import Rates.EncodingDefs

/-! # Deciding exponential stability with a global Lipschitz bound and an ISS estimate -/

noncomputable section
namespace Rates
open Real Set

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}
    {e : ℕ} {c : ℕ → ℝ}

namespace DoubleLog

/-- One uniform lower bound follows from the finite-case polynomial
estimate, using Q(y) ≤ 1 + Q(y)². -/
theorem ges_of_finite (h : Encodes U Q N) (hc : Tuned Q c)
    (hf : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) : GES (field Q c e) := by
  obtain ⟨B, hB⟩ := h.finite e hf
  have hd (y : ℝ) : 1 ≤ (2+|B|) * damping Q e y := by
    have h1 := weight_one Q e y
    have h0 := one_pos.trans_le h1
    rw [damping, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hh : Q e y ≤ weight Q e y := by
      unfold weight
      nlinarith [sq_nonneg (Q e y - 1/2)]
    linarith [hB y, le_abs_self B, mul_le_mul_of_nonneg_left h1 (abs_nonneg B)]
  have hs : Sector (field Q c e) (2+|B|) := by
    intro x
    rw [field]
    linarith [mul_le_mul_of_nonneg_left (hd (clock (c e) x)) (sq_nonneg x)]
  have hl := ((field_syntax h.q hc).analytic e).contDiff.locallyLipschitz
  exact ⟨1, 1/(2+|B|), le_rfl, by positivity, hs.estimate hl (zero _ _ _) (by positivity)⟩

/-- A linear sector bounds every root accessible through the logarithmic
change of variables. The one-sided derivative theorem supplies such a
sector whenever the field is globally exponentially stable. -/
theorem finite_of_ges (h : Encodes U Q N) (hc : Tuned Q c) (hg : GES (field Q c e)) :
    Set.Finite {p : ℕ × ℕ | U e p.1 p.2} := by
  obtain ⟨K,d,hK,hd,he⟩ := hg
  let A := OneSided.constant K d 1
  have hs : Sector (field Q c e) A :=
    OneSided.sector ((field_syntax h.q hc).analytic e).contDiff (zero _ _ _) he hK hd
      one_pos (Or.inr (fun x => (derivative_bounds h.q hc e x).1))
  obtain ⟨R,hR⟩ := exists_nat_ge A
  refine ((finite_Iic R).prod (finite_Iic R)).subset ?_
  rintro ⟨j,n⟩ hu
  obtain ⟨r,hr,-,hj,hn,hq,-⟩ := h.large e j n hu
  obtain ⟨x,hx,hy⟩ := onto (hc.pos e) (one_pos.trans_le hr)
  have hw : weight Q e r = 1 := by simp [weight,hq]
  have h1 : 1 ≤ A * (1/(1+r^2)) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hx.ne')).mp
    have hx' := hs x
    rw [field, hy, damping, hw] at hx'
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h1
  have hb : r ≤ R := by nlinarith
  exact ⟨Nat.cast_le.mp (hj.trans hb), Nat.cast_le.mp (hn.trans hb)⟩

end DoubleLog

structure LogFamily (g : ℕ → ℝ → ℝ) : Prop where
  logarithmic : Logarithmic g
  zero : ∀ e, g e 0 = 0
  odd : ∀ e, Function.Odd (g e)
  slope : ∀ e, HasDerivAt (g e) (-1) 0
  inward : ∀ e, Inward (g e)
  lipschitz : ∀ e, LipschitzWith 1 (g e)
  bounds : ∀ e x, -1 ≤ deriv (g e) x ∧ deriv (g e) x < 0
  forced : ∀ e, ForcedEstimate (g e) DoubleLog.beta DoubleLog.gamma

theorem LogFamily.gain {g : ℕ → ℝ → ℝ} (h : LogFamily g) (e : ℕ) :
    Gain (g e) (fun U => 4*U + 4*U^2) :=
  ⟨DoubleLog.gamma_KInf, _, DoubleLog.beta_KL, h.forced e⟩

/-- The analytic part of the Lipschitz hardness result. -/
theorem Encodes.log_family (h : Encodes U Q N) :
    ∃ g : ℕ → ℝ → ℝ, LogFamily g ∧
      ∀ e, GES (g e) ↔ Set.Finite {p : ℕ × ℕ | U e p.1 p.2} := by
  obtain ⟨c,hc⟩ := DoubleLog.tuned h.q
  exact ⟨_, ⟨DoubleLog.field_syntax h.q hc, DoubleLog.zero _ _, DoubleLog.odd _ _,
    DoubleLog.slope h.q hc, DoubleLog.inward _ _, DoubleLog.lipschitz h.q hc,
    DoubleLog.derivative_bounds h.q hc, DoubleLog.forced h.q hc⟩,
    fun _ => ⟨DoubleLog.finite_of_ges h hc, DoubleLog.ges_of_finite h hc⟩⟩

end Rates
