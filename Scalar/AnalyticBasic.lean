import Scalar.Phase
import Scalar.Syntax

/-!
# The analytic phase-line test

The estimates and conclusions here concern the extension by zero.
They do not require individual gates in the expression to be regular
at the origin.
-/
noncomputable section
open Set Filter
open scoped Topology

namespace Scalar

namespace Expr

/-- Promise used for the decision problems of Section 4. -/
def AnalyticInput (a : Expr) : Prop := a.Regular ∧ AnalyticAt ℝ a.field 0

theorem analyticAt_eval {a : Expr} {x : ℝ} (h : a.Defined x) :
    AnalyticAt ℝ a.eval x := by
  induction a with
  | nat k => exact analyticAt_const
  | var => exact analyticAt_id
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | sub a b ha hb => exact (ha h.1).sub (hb h.2)
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | div a b ha hb => exact (ha h.1).div (hb h.2.1) h.2.2
  | sin a ha => exact Real.analyticAt_sin.comp (ha h)
  | exp a ha => exact (ha h).rexp

theorem AnalyticInput.analytic {a : Expr} (h : a.AnalyticInput) :
    AnalyticOnNhd ℝ a.field univ := by
  intro x _
  by_cases hx : x = 0
  · exact hx.symm ▸ h.2
  apply (analyticAt_eval (h.1 x hx)).congr
  filter_upwards [isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℝ))) |>.mem_nhds hx]
    with y hy
  exact (ite_eq_right hy).symm

theorem AnalyticInput.valid {a : Expr} (h : a.AnalyticInput) : a.Valid :=
  ⟨h.1, h.analytic.contDiff⟩

theorem AnalyticInput.lipschitz {a : Expr} (h : a.AnalyticInput) :
    LocallyLipschitz a.field := h.analytic.contDiff.locallyLipschitz

end Expr

variable {f : ℝ → ℝ} {k : ℕ} {c : ℝ} {r : ℚ}

/-- A nonzero leading coefficient together with the uniform error
estimate of Theorem 4.1. -/
structure LeadingBound (f : ℝ → ℝ) (k : ℕ) (c : ℝ) (r : ℚ) : Prop where
  order_pos : 0 < k
  coeff_ne : c ≠ 0
  radius_pos : 0 < r
  estimate : ∀ x : ℝ, x ≠ 0 → |x| ≤ (r : ℝ) → |f x / x ^ k - c| < |c| / 2

/-- Qualitative factorization and a rational radius for all real analytic
germs. This existence statement does not select the data effectively. -/
theorem analytic_factorization (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hn : analyticOrderAt f 0 ≠ ⊤) :
    ∃ (c : ℝ) (r : ℚ), LeadingBound f (analyticOrderNatAt f 0) c r ∧
      Tendsto (fun x ↦ f x / x ^ analyticOrderNatAt f 0) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨g,hg,hc,he⟩ := ha.analyticOrderAt_ne_top.mp hn
  let k := analyticOrderNatAt f 0
  have hk : 0 < k := by
    by_contra! heq
    have hk0 : analyticOrderNatAt f 0 = 0 := Nat.eq_zero_of_le_zero heq
    have := he.eq_of_nhds
    simp [h0, hk0] at this
    exact hc this.symm
  have hq : (fun x ↦ f x / x ^ k) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne
    change x ≠ 0 at hne
    simp only [hx, sub_zero, smul_eq_mul, k]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hne)
  have hc' : 0 < |g 0| / 2 := half_pos (abs_pos.mpr hc)
  have ht := (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hq.symm
  obtain ⟨ε,hε,hbound⟩ := Metric.eventually_nhds_iff.mp
    (he.and (hg.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (g 0) hc')))
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hε
  refine ⟨g 0, r, ⟨hk,hc,by exact_mod_cast hr,?_⟩, ht⟩
  intro x hx hxr
  obtain ⟨hfx,hgx⟩ := hbound (y := x) (by simpa [Real.dist_eq] using hxr.trans_lt hr')
  simp only [hfx, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
  simpa [Metric.mem_ball, Real.dist_eq] using hgx

/-- The zero germ supplies arbitrarily small stationary barriers and no
interval of attraction. -/
theorem zero_germ_tests (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hz : analyticOrderAt f 0 = ⊤) : ¬ Isolated f ∧ LS f ∧ ¬ LAS f := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (analyticOrderAt_eq_top.mp hz)
  have nh : ¬ Isolated f := by
    rintro ⟨r,hr,hne⟩
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr hε)
    rw [lt_min_iff] at hx'
    exact hne x hx.ne' (by rw [abs_of_pos hx]; exact hx'.1)
      (h (by simpa [Real.dist_eq, abs_of_pos hx] using hx'.2))
  refine ⟨nh,(ls_iff hf h0).mpr ?_, fun hh ↦ nh (hh.isolated hf h0)⟩
  intro r hr
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr hε)
  rw [lt_min_iff] at hx'
  have hpx := h (y := x) (by simpa [Real.dist_eq, abs_of_pos hx] using hx'.2)
  have hnx := h (y := -x) (by simpa [Real.dist_eq, abs_of_pos hx] using hx'.2)
  exact ⟨⟨-x,neg_lt_neg hx'.1,neg_neg_of_pos hx,hnx.ge⟩,⟨x,hx,hx'.1,hpx.le⟩⟩

namespace LeadingBound

variable (h : LeadingBound f k c r)
include h

theorem quotient_sign {x : ℝ} (hx : x ≠ 0) (hxr : |x| ≤ (r : ℝ)) :
    (f x / x ^ k < 0 ↔ c < 0) ∧ (0 < f x / x ^ k ↔ 0 < c) := by
  have he := abs_lt.mp (h.estimate x hx hxr)
  rcases lt_or_gt_of_ne h.coeff_ne with hc | hc
  · rw [abs_of_neg hc] at he
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_pos hc] at he
    constructor <;> constructor <;> intro <;> linarith

theorem ne_zero {x : ℝ} (hx : x ≠ 0) (hxr : |x| ≤ (r : ℝ)) :
    f x ≠ 0 := by
  have he := h.estimate x hx hxr
  intro hzero
  simp only [hzero, zero_div, zero_sub, abs_neg] at he
  linarith [abs_nonneg c]

theorem isolated : Isolated f :=
  ⟨r, by exact_mod_cast h.radius_pos, fun _ hx hxr ↦ h.ne_zero hx hxr.le⟩

theorem inward (hk : Odd k) (hc : c < 0) {x : ℝ} (hx : x ≠ 0)
    (hxr : |x| ≤ (r : ℝ)) : x * f x < 0 := by
  have he := (h.quotient_sign hx hxr).1.mpr hc
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hp' : 0 < f x := by
      have := (div_lt_iff_of_neg (hk.pow_neg hn)).mp he
      simpa using this
    exact mul_neg_of_neg_of_pos hn hp'
  · have hn' : f x < 0 := by
      have := (div_lt_iff₀ (pow_pos hp k)).mp he
      simpa using this
    exact mul_neg_of_pos_of_neg hp hn'

theorem las_iff_odd_neg (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    LAS f ↔ Odd k ∧ c < 0 := by
  rw [las_iff hf h0]
  constructor
  · rintro ⟨d,hd,hsgn⟩
    have hr : 0 < (r : ℝ) := by exact_mod_cast h.radius_pos
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hd hr)
    obtain ⟨hxd,hxr⟩ := lt_min_iff.mp hx'
    have hpos := hsgn x hx.ne' (by rwa [abs_of_pos hx])
    have hneg := hsgn (-x) (neg_ne_zero.mpr hx.ne') (by rwa [abs_neg, abs_of_pos hx])
    have hn : f x < 0 := neg_of_mul_neg_right hpos hx.le
    have hp : 0 < f (-x) := pos_of_mul_neg_right hneg (neg_nonpos.mpr hx.le)
    have hc := (h.quotient_sign hx.ne' (by rw [abs_of_pos hx]; exact hxr.le)).1.mp
      (div_neg_of_neg_of_pos hn (pow_pos hx k))
    refine ⟨?_, hc⟩
    rcases Nat.even_or_odd k with hke | hko
    · have hbad := (h.quotient_sign (neg_ne_zero.mpr hx.ne')
        (by rw [abs_neg, abs_of_pos hx]; exact hxr.le)).1.mpr hc
      rw [hke.neg_pow] at hbad
      exact False.elim ((div_pos hp (pow_pos hx k)).not_ge hbad.le)
    · exact hko
  · rintro ⟨hk,hc⟩
    exact ⟨r,by exact_mod_cast h.radius_pos, fun _ hx hxr ↦ h.inward hk hc hx hxr.le⟩

theorem ls_iff_odd_neg (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    LS f ↔ Odd k ∧ c < 0 :=
  (ls_iff_las_of_isolated hf h0 h.isolated).trans (h.las_iff_odd_neg hf h0)

theorem interval_subset (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hlas : LAS f) :
    Icc (-(r : ℝ)) r ⊆ Basin f := by
  obtain ⟨hk,hc⟩ := (h.las_iff_odd_neg hf h0).mp hlas
  exact fun x hx ↦ mem_basin_of_sign hf h0
    (fun _ hn hy ↦ h.inward hk hc hn (hy.trans (abs_le.mpr hx)))

end LeadingBound

theorem analytic_isolated_iff (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hf : LocallyLipschitz f) : Isolated f ↔ analyticOrderAt f 0 ≠ ⊤ := by
  refine ⟨fun hi hz ↦ (zero_germ_tests hf h0 hz).1 hi, fun hn ↦ ?_⟩
  obtain ⟨_,_,h,_⟩ := analytic_factorization ha h0 hn
  exact h.isolated

end Scalar
