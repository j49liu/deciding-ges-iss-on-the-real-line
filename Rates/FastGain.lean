import Rates.FastFields
import Rates.Language
import Rates.Forced

/-! # Quantitative consequences of the two force bounds -/

noncomputable section
namespace Rates
open Real Set Filter

def Nominal (K : ℝ) (f : ℝ → ℝ) := Promises f ∧ Estimate f K 1

/-- The promised estimate includes the exact transient K exp(−t/2). -/
def Quadratic (K a b : ℝ) (f : ℝ → ℝ) :=
  Nominal K f ∧ Gain f (fun U => a*U+b*U^2) ∧
    ForcedEstimate f (fun r t => K*exp (-(1/2)*t)*r) (fun U => a*U+b*U^2)

variable {K a b : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

theorem linear_iff_sector (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    LinearGain f ↔ ∃ c : ℝ, 0 < c ∧ Sector f c := by
  exact exists_congr fun _ => and_congr_right fun hc => linear_gain_iff hf h0 hc

theorem KInf.quadratic (ha : 0 < a) (hb : 0 ≤ b) : KInf (fun U => a*U+b*U^2) := by
  refine ⟨by simp, by fun_prop, ?_, ?_⟩
  · intro x hx y _ hxy
    have hx₀ : 0 ≤ x := hx
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy ha)
      (mul_le_mul_of_nonneg_left (by gcongr) hb)
  · apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M/a)] with x hx
    exact le_add_of_le_of_nonneg (by linarith [(div_le_iff₀ ha).mp hx]) (by positivity)

theorem quadratic_of_threshold (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : LocallyLipschitz f) (h0 : f 0 = 0) (h : Nominal K f)
    (ht : ∀ x U : ℝ, 0 ≤ U → a*U+b*U^2 ≤ |x| → 2*U ≤ |f x|) :
    Quadratic K a b f := by
  have hg := KInf.quadratic ha hb
  have he := gain_exp_of_threshold hf h0 h.1.2.2 hg (fun U hu x => ht x U hu)
    hK one_pos h.2
  exact ⟨h, ⟨hg, _, KL.exp (one_pos.trans_le hK) (by norm_num : (0:ℝ) < 1/2), he⟩, he⟩

theorem FastFamily.nominal (h : FastFamily g K) (e : ℕ) : Nominal K (g e) :=
  ⟨⟨h.odd e, h.slope e, h.inward e⟩, h.estimate e⟩

/-- At unit overshoot the identity gain is always valid. -/
theorem unit_gain (h : Estimate f 1 1) (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    Gain f (fun U => U) := by
  have hh : Estimate f 1 (1/1) := by simpa using h
  simpa using (linear_gain_iff_estimate hf h0 (one_pos : (0:ℝ) < 1)).mpr hh

/-- For an infinite column, a single fixed constant input gives equilibria
arbitrarily far out on the positive ray. -/
theorem ColumnEvidence.equilibria {U : ℕ → ℕ → ℕ → Prop}
    (h : ColumnEvidence U g) (hf : ∀ e, LocallyLipschitz (g e)) (h0 : ∀ e, g e 0 = 0)
    (he : ∀ e, Estimate (g e) K 1) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ e j, Set.Infinite {n | U e j n} →
      ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ g e x + A*(1+j) = 0 := by
  obtain ⟨A,hA,hh⟩ := h.hit
  refine ⟨A,hA, ?_⟩
  intro e j hj R
  obtain ⟨B,hB⟩ := exists_nat_ge R
  obtain ⟨n,hn,hBn⟩ := hj.exists_gt B
  obtain ⟨s,hs,hs'⟩ := hh e j n hn
  let v := (A:ℝ)*(1+j)
  obtain ⟨y,hy,hy'⟩ := (he e).unbounded_speed (hf e) (h0 e) one_pos s v
  have hv : -v ∈ Icc (g e y) (g e s) := ⟨by linarith, (abs_le.mp hs').1⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hy (hf e).continuous.continuousOn hv
  refine ⟨x,hB.trans ((Nat.cast_le.mpr hBn.le).trans (hs.trans hx.1)),?_⟩
  change g e x + v = 0
  rw [hx', neg_add_cancel]

end Rates
