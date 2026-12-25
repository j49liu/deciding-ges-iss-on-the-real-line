import Rates.ForcedNecessary

/-! # Exact linear input gains and exponential decay with unit overshoot -/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology
variable {f u y : ℝ → ℝ} {c x t U : ℝ}

theorem Sector.inward (hs : Sector f c) (hc : 0 < c) : Inward f := by
  intro x hx
  have h : 0 < (-c) * (x * f x) := by
    rw [← mul_assoc]
    exact (sq_pos_of_ne_zero hx).trans_le (hs x)
  exact neg_of_mul_pos_right h (neg_nonpos.mpr hc.le)

theorem Sector.reflect (hs : Sector f c) : Sector (reflectField f) c := by
  intro x
  simpa [reflectField] using hs (-x)

theorem Sector.bound (hs : Sector f c) (hc : 0 < c) (h0 : f 0 = 0) (hx : 0 ≤ x) :
    f x ≤ -(1/c) * x := by
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx, h0]
  · apply le_of_mul_le_mul_left _ (mul_pos hc hx)
    have eq : c*x * (-(1/c)*x) = -(x^2) := by field_simp
    rw [eq]
    linarith [hs x]

private theorem linear_upper (hs : Sector f c) (hc : 0 < c) (h0 : f 0 = 0)
    (hy : ForcedTrajectory f u x y) (hu : InputBound u U) (ht : 0 ≤ t) :
    y t ≤ exp (-(1/c)*t)*|x| + c*(1 - exp (-(1/c)*t))*U := by
  let a := -(1/c)
  let z (s : ℝ) := exp (a*s)*|x| + c*(1 - exp (a*s))*U
  have hz (s : ℝ) (hs : 0 ≤ s) : 0 ≤ z s := by
    have hb : exp (a*s) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs)
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hb)) hu.1)
  have hd (s : ℝ) : HasDerivAt z (a * z s + U) s := by
    have h := ((hasDerivAt_id' s).const_mul a).exp
    convert (h.mul_const |x|).add (((h.const_sub 1).const_mul c).mul_const U) using 1
    · dsimp [z, a]
      field_simp
      ring
  apply (hy.segment hu t).compare hu (left_mem_Icc.mpr ht) (z := z) (v := fun s => a*z s+U)
    (k := a) (by unfold z; fun_prop) (fun s _ => (hd s).hasDerivWithinAt)
  · simpa [z, hy.1] using le_abs_self x
  · intro s hstime hs'
    have hf : f (y s) ≤ a * y s := hs.bound hc h0 ((hz s hstime.1).trans hs')
    linarith

/-- The optimal comparison retains the transient factor in front of U. -/
theorem Sector.forced_bound (hs : Sector f c) (hc : 0 < c) (h0 : f 0 = 0)
    (hy : ForcedTrajectory f u x y) (hu : InputBound u U) (ht : 0 ≤ t) :
    |y t| ≤ exp (-(1/c)*t)*|x| + c*(1 - exp (-(1/c)*t))*U := by
  have hn := linear_upper hs.reflect hc (by simp [reflectField, h0]) hy.neg hu.neg ht
  simp only [Pi.neg_apply, abs_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, linear_upper hs hc h0 hy hu ht⟩

theorem Sector.gain (hs : Sector f c) (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hc : 0 < c) :
    Gain f (fun U => c * U) := by
  refine ⟨KInf.linear hc, _, KL.exp (K := 1) one_pos (c := 1/c) (by positivity),
    fun u U hu x => ⟨exists_forced hf h0 (hs.inward hc) hu x, fun y hy t ht => ?_⟩⟩
  rw [one_mul]
  apply (hs.forced_bound hc h0 hy hu ht).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_pos hc (exp_pos (-(1/c)*t))]) hu.1)

theorem linear_gain_iff (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hc : 0 < c) :
    Gain f (fun U => c * U) ↔ Sector f c := by
  refine ⟨fun h x => ?_, fun hs => hs.gain hf h0 hc⟩
  by_cases hx : x = 0
  · simp [hx]
  have hold := mul_le_mul_of_nonneg_left (h.hold x) (abs_nonneg x)
  change |x| * |x| ≤ |x| * (c * |f x|) at hold
  rw [← sq, sq_abs, mul_left_comm, ← abs_mul, abs_of_neg (h.inward hf h0 x hx)] at hold
  linarith

theorem Sector.estimate (hs : Sector f c) (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hc : 0 < c) : Estimate f 1 (1/c) := by
  refine ⟨fun x => ?_, fun x y hy t ht => ?_⟩
  · obtain ⟨y, hy⟩ := exists_forced hf h0 (hs.inward hc) InputBound.zero x
    exact ⟨y, forced_zero_iff.mp hy⟩
  · simpa using hs.forced_bound hc h0 (forced_zero_iff.mpr hy) InputBound.zero ht

/-- Differentiate the inequality x y(t) ≤ exp(-t/c) x² at t = 0 from
the right. The factor x treats both half-lines at once. -/
theorem sector_of_estimate (he : Estimate f 1 (1/c)) (hc : 0 < c) : Sector f c := by
  intro x
  obtain ⟨y, hy⟩ := he.1 x
  have hd := ((hy.2 0 (mem_Ici.mpr le_rfl)).const_mul x).mono Ioi_subset_Ici_self
  rw [hy.1] at hd
  have hd' := (((hasDerivAt_id' (0 : ℝ)).const_mul (-(1/c))).exp.mul_const (x^2)).hasDerivWithinAt (s := Ioi 0)
  have hle := le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hd)
    ((hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hd') (by
    filter_upwards [self_mem_nhdsWithin] with s hs'
    rw [slope_def_field, slope_def_field]
    have hb := mul_le_mul_of_nonneg_left (he.2 _ _ hy s (le_of_lt hs')) (abs_nonneg x)
    rw [one_mul, mul_left_comm, ← sq, sq_abs, ← abs_mul, sq] at hb
    simp only [hy.1, mul_zero, exp_zero, one_mul, sub_zero, sq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub ((le_abs_self _).trans hb) le_rfl) (le_of_lt hs'))
  simp only [mul_zero, exp_zero, one_mul] at hle
  field_simp at hle
  linarith

theorem linear_gain_iff_estimate (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hc : 0 < c) :
    Gain f (fun U => c * U) ↔ Estimate f 1 (1/c) :=
  (linear_gain_iff hf h0 hc).trans ⟨fun h => h.estimate hf h0 hc, fun h => sector_of_estimate h hc⟩

end Rates
