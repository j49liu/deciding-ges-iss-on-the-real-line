import Rates.EncodingDefs
import Rates.Transit

/-! # Long transit times
We use a polynomial in Q for the slowdown. The degree of the outer power
is fixed after bounding the first derivative.
-/
noncomputable section
namespace Rates
open Scalar Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem Restricted.locLip {f : ℕ → ℝ → ℝ} (h : Restricted f) (e : ℕ) :
    LocallyLipschitz (f e) := (h.sineRing.analytic_line e).contDiff.locallyLipschitz

theorem Estimate.weaken {f : ℝ → ℝ} {K c K' c' : ℝ} (h : Estimate f K c) (hk : 0 ≤ K)
    (hK : K ≤ K') (hc : c' ≤ c) : Estimate f K' c' := by
  refine ⟨h.1, fun x g hg t ht => (h.2 x g hg t ht).trans ?_⟩
  have := hk.trans hK
  gcongr

namespace Slow

def base (Q : ℕ → ℝ → ℝ) (e : ℕ) (x : ℝ) :=
  (1-(x*Q e x)^2)^2 + 2*x^2*Q e x^4

def field (Q : ℕ → ℝ → ℝ) (m e : ℕ) (x : ℝ) := -x * base Q e x^m

variable {Q : ℕ → ℝ → ℝ} {U : ℕ → ℕ → ℕ → Prop} {N : ℝ → ℝ}
  {x : ℝ} {m e : ℕ}

theorem base_res (h : Restricted Q) : Restricted (base Q) := by
  have two : Restricted (fun _ _ => 2) := by simpa using Restricted.natCast 2
  exact ((Restricted.one.sub ((Restricted.time.mul h).pow 2)).pow 2).add
    ((two.mul (Restricted.time.pow 2)).mul (h.pow 4))

theorem field_res (h : Restricted Q) (m : ℕ) : Restricted (field Q m) :=
  Restricted.time.neg.mul ((base_res h).pow m)

theorem positive (Q : ℕ → ℝ → ℝ) (e : ℕ) (x : ℝ) : 0 < base Q e x := by
  by_cases hx : x = 0
  · simp [base,hx]
  by_cases h : Q e x = 0
  · simp [base,h]
  unfold base
  positivity

theorem inward (Q : ℕ → ℝ → ℝ) (m e : ℕ) : Inward (field Q m e) := by
  intro x hx
  rw [field, ← mul_assoc, mul_neg, ← sq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx)) (pow_pos (positive _ _ _) _)

theorem base_one (h : 1 ≤ Q e x) : 1 ≤ base Q e x := by
  have hh : 1 ≤ Q e x ^ 2 := one_le_pow₀ h
  have hn := mul_nonneg (show 0 ≤ 2 * x^2 * (Q e x)^2 by positivity) (sub_nonneg.mpr hh)
  unfold base
  nlinarith only [hn, sq_nonneg ((x * Q e x)^2)]


theorem odd (h : Encodes U Q N) (m e : ℕ) : Function.Odd (field Q m e) := by
  intro x
  simp [field,base,h.even]

theorem slope (h : Restricted Q) (m e : ℕ) : HasDerivAt (field Q m e) (-1) 0 := by
  have hd := ((((base_res h).sineRing.analytic_line e) 0 (mem_univ _)).differentiableAt.hasDerivAt.pow m)
  convert (hasDerivAt_id' (0:ℝ)).neg.mul hd using 1
  · rfl
  · simp [base]

theorem estimate_one {c : ℝ} (h : Restricted Q) (hm : ∀ x, c ≤ base Q e x^m) :
    Estimate (field Q m e) 1 c := by
  have hg := ((gas_iff ((field_res h m).locLip e) (by simp [field])).mpr (inward _ _ _)).2
  refine ⟨fun x => (hg x).imp (fun _ h => h.1),fun x g hγ t ht => ?_⟩
  rw [one_mul]
  apply hγ.exp_decay _ t ht
  intro y _
  unfold field
  nlinarith only [mul_nonneg (sq_nonneg (g y)) (sub_nonneg.mpr (hm (g y)))]

theorem finite_tail (h : Encodes U Q N) (hs : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ |x| → 1 ≤ Q e x := by
  obtain ⟨B,hB⟩ := h.finite e hs
  refine ⟨1+|B|,by simp,fun x hx => le_trans ?_ (hB x)⟩
  nlinarith [le_abs_self B, sq_abs x, abs_nonneg B]

theorem lower (h : Encodes U Q N) (hs : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ base Q e x^m := by
  obtain ⟨R,hR,hb⟩ := finite_tail h hs
  have hcont := ((base_res h.q).locLip e).continuous.pow m
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -R ≤ R by linarith)) hcont.continuousOn
  refine ⟨min 1 (base Q e x^m),lt_min one_pos (pow_pos (positive _ _ _) _),fun y => ?_⟩
  rcases le_total R |y| with hy|hy
  · exact (min_le_left _ _).trans (one_le_pow₀ (base_one (hb y hy)))
  · exact (min_le_right _ _).trans (hx (show y ∈ Icc (-R) R from abs_le.mp hy))

private def excess (A x : ℝ) := x⁻¹ + A/(1+x)^2

theorem upper_time {f : ℝ → ℝ} {A : ℝ} (hf : Continuous f) (hi : Inward f)
    (hA : 0 ≤ A) (hp : ∀ x : ℝ, 0 < x → (-f x)⁻¹ ≤ excess A x) :
    TimeBound f (exp A) 1 := by
  intro a b ha hab
  have hb := ha.trans_le hab
  have hx (x : ℝ) (h : x ∈ uIcc a b) : 0 < x := lt_of_lt_of_le (lt_min ha hb) h.1
  have hc : ContinuousOn (excess A) (uIcc a b) :=
    (continuousOn_id.inv₀ fun x h => (hx x h).ne').add
      (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow _)
        fun x h => pow_ne_zero _ (ne_of_gt (add_pos one_pos (hx x h))))
  have hd (x : ℝ) (h : x ∈ uIcc a b) :
      HasDerivAt (fun x => log x - A/(1+x)) (excess A x) x := by
    have h1 := hx x h
    convert (hasDerivAt_log h1.ne').sub
      ((hasDerivAt_const x A).div ((hasDerivAt_id' x).const_add 1) (show 1+x ≠ 0 by positivity)) using 1
    simp [excess,sub_eq_add_neg,neg_div]
  rw [one_mul,log_exp,log_div hb.ne' ha.ne']
  refine (integral_mono_on hab (inv_int hf hi ha hb) hc.intervalIntegrable
    (fun x h => hp x (ha.trans_le h.1))).trans ?_
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  linarith [div_nonneg hA (show 0 ≤ 1+b by positivity),
    div_le_self hA (show 1 ≤ 1+a by linarith)]

theorem finite_estimate (h : Encodes U Q N) (hs : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) (m : ℕ) :
    (∃ c, 0 < c ∧ Estimate (field Q m e) 1 c) ∧ (∃ K, 1 ≤ K ∧ Estimate (field Q m e) K 1) := by
  obtain ⟨R,hR,hb⟩ := finite_tail h hs
  obtain ⟨c,hc,hl⟩ := lower h hs m
  refine ⟨⟨c,hc,estimate_one h.q hl⟩, ?_⟩
  let A := (1+R)^2 / c
  have hA : 0 ≤ A := by unfold A; positivity
  have hlip := (field_res h.q m).locLip e
  refine ⟨exp A,one_le_exp_iff.mpr hA,
    odd_estimate hlip (odd h m e) (inward _ _ _) (exp_pos _)
      (upper_time hlip.continuous (inward _ _ _) hA ?_)⟩
  intro x hx
  simp only [field,neg_mul,neg_neg,excess]
  by_cases hq : 1 ≤ Q e x
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact inv_anti₀ hx (le_mul_of_one_le_right hx.le (one_le_pow₀ (base_one hq)))
  have hr : x ≤ R := by
    by_contra! hr
    exact hq (hb x (hr.le.trans (le_abs_self _)))
  have hx1 : 1 ≤ x := le_of_not_gt fun hlt => hq (h.unit _ _ (by simpa [abs_of_pos hx] using hlt.le))
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    _ ≤ c⁻¹ := inv_anti₀ hc ((hl x).trans (le_mul_of_one_le_left (hc.le.trans (hl x)) hx1))
    _ ≤ A / (1+x)^2 := by
      unfold A
      field_simp
      gcongr

theorem shift (h : Encodes U Q N) {n j : ℕ} (hu : U e j n) :
    ∃ s : ℝ, 1 ≤ s ∧ e ≤ s ∧ j ≤ s ∧ n ≤ s ∧ s*Q e s=1 := by
  obtain ⟨r,hr,he,hj,hn,hz,_⟩ := h.large e j n hu
  obtain ⟨y,hy,hq⟩ := h.peaks e r
  have ht : 1 ≤ y * Q e y := one_le_mul_of_one_le_of_one_le (hr.trans hy) hq
  obtain ⟨s,hs,h1⟩ := intermediate_value_Icc hy
    (continuous_id.mul (h.q.locLip e).continuous).continuousOn
    (show (1:ℝ) ∈ Icc (r*Q e r) (y*Q e y) from ⟨by simp [hz],ht⟩)
  exact ⟨s,hr.trans hs.1,he.trans hs.1,hj.trans hs.1,hn.trans hs.1,h1⟩

theorem long_base (h : Restricted Q) :
    ∃ (L : ℝ) (d : ℕ), 1 ≤ L ∧ ∀ (e : ℕ) (s : ℝ), 1 ≤ s → e ≤ s → s*Q e s=1 →
    ∀ x ∈ Icc s (s + (L*s^(d+1))⁻¹), base Q e x ≤ 3/s := by
  obtain ⟨C,d,hC,hb⟩ := (base_res h).derivative_bound 1
  let L := 1+C*4^d
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L,d,hL,fun e s hs he hq x hx => ?_⟩
  have hs' : 0 < s := by linarith
  have hL' : 0 < L := by linarith
  have hi : (L*s^(d+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hs))
  have hm (y : ℝ) (hy : y ∈ Icc s x) : ‖deriv (base Q e) y‖ ≤ L*s^d := by
    rw [Real.norm_eq_abs,← iteratedDeriv_one]
    refine (hb _ _).trans ?_
    calc
      _ ≤ C * (4*s)^d := by
        rw [abs_of_pos (hs'.trans_le hy.1)]
        have := hs'.trans_le hy.1
        gcongr
        linarith [hx.2,hy.2]
      _ ≤ L*s^d := by rw [mul_pow, ← mul_assoc]; gcongr; unfold L; linarith
  have hdiff := (convex_Icc s x).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (((base_res h).sineRing.analytic_line e) y (mem_univ _)).differentiableAt)
    hm (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdiff
  have ha : base Q e s ≤ 2/s := by
    have hq' : Q e s = 1 / s := by rw [eq_div_iff hs'.ne',mul_comm,hq]
    unfold base
    rw [hq,hq']
    field_simp
    nlinarith
  have hd : base Q e x - base Q e s ≤ 1/s :=
    calc
      _ ≤ L*s^d * (x-s) := (le_abs_self _).trans hdiff
      _ ≤ L*s^d * (L*s^(d+1))⁻¹ := by gcongr; linarith [hx.2]
      _ = 1/s := by rw [pow_succ]; field_simp
  rw [show (3:ℝ)/s = 2/s + 1/s by ring]
  linarith

theorem slow_location (h : Encodes U Q N) :
    ∃ (m : ℕ) (A : ℝ), 1 ≤ m ∧ 0 < A ∧ ∀ e j n, U e j n →
      ∃ a b : ℝ, 1 ≤ a ∧ e ≤ a ∧ j ≤ a ∧ n ≤ a ∧ a < b ∧ b ≤ 2*a ∧
        a ≤ A * Time (field Q m e) a b := by
  obtain ⟨L,d,hL,hb⟩ := long_base h.q
  let m := d + 3
  have hL' : 0 < L := by linarith
  let A := 2*L*3^m
  have ha : 0 < A := by unfold A; positivity
  refine ⟨m,A,by unfold m; omega,ha,fun e j n hu => ?_⟩
  obtain ⟨s,hs,he,hj,hn,hq⟩ := shift h hu
  have hs' : 0 < s := by linarith
  let w := (L*s^(d+1))⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hi : w ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hs))
  have hw' : s ≤ s + w := by linarith
  refine ⟨s,s+w,hs,he,hj,hn,by linarith,by linarith,?_⟩
  have hc (x : ℝ) (hx : x ∈ Icc s (s+w)) :
      (2*s*(3/s)^m)⁻¹ ≤ (-field Q m e x)⁻¹ := by
    have hpos := positive Q e x
    have hx' := hs'.trans_le hx.1
    simp only [field,neg_mul,neg_neg]
    apply inv_anti₀ (by positivity)
    gcongr
    · linarith [hx.2]
    · exact hb e s hs he hq x hx
  have hm := integral_mono_on hw' intervalIntegrable_const
    (inv_int ((field_res h.q m).locLip e).continuous (inward _ _ _) hs' (hs'.trans_le hw')) hc
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm ha.le)
  unfold A w m
  rw [div_pow, pow_add s d 3, pow_succ]
  field_simp
  ring

theorem long_crossing (h : Encodes U Q N) :
    ∃ m L : ℕ, 1 ≤ m ∧ 0 < L ∧ ∀ e j n, U e j n →
      ∃ a b : ℝ, 1 ≤ a ∧ e ≤ a ∧ j ≤ a ∧ n ≤ a ∧ a < b ∧ b ≤ 2*a ∧
        a / L ≤ Time (field Q m e) a b := by
  obtain ⟨m,A,hm,hA,hb⟩ := slow_location h
  obtain ⟨L,hL⟩ := exists_nat_gt A
  have hL' := hA.trans hL
  refine ⟨m,L,hm,by exact_mod_cast hL',fun e j n hu => ?_⟩
  obtain ⟨a,b,ha,he,hj,hn,hab,hba,ht⟩ := hb e j n hu
  refine ⟨a,b,ha,he,hj,hn,hab,hba,?_⟩
  rw [mul_comm] at ht
  exact (div_le_div_of_nonneg_left (zero_le_one.trans ha) hA hL.le).trans
    ((div_le_iff₀ hA).mpr ht)

theorem slow_time (h : Encodes U Q N) :
    ∃ (m : ℕ) (A : ℝ), 1 ≤ m ∧ 0 < A ∧ ∀ e j n, U e j n →
      ∃ a b : ℝ, 1 ≤ a ∧ n ≤ a ∧ a ≤ b ∧ b ≤ 2*a ∧
        (n:ℝ) ≤ A * Time (field Q m e) a b := by
  obtain ⟨m,A,hm,hA,hb⟩ := slow_location h
  refine ⟨m,A,hm,hA,fun e j n hu => ?_⟩
  obtain ⟨a,b,ha,_,_,hn,hlab,hba,ht⟩ := hb e j n hu
  exact ⟨a,b,ha,hn,hlab.le,hba,hn.trans ht⟩

end Slow
end Rates
