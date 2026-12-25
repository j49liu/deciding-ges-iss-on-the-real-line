import Rates.Compact
import Rates.Transit

/-! Rational lower certificates for crossing times.
Each edge costs a positive rational duration. A finite path is checkable
even if the formula has a zero or points the wrong way. -/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Set Real Filter intervalIntegral MeasureTheory Relation
open scoped Topology

abbrev Node := QCode × QCode

def Edge (f : ℝ → ℝ) (p q : Node) : Prop :=
  val p.1 < val q.1 ∧ val p.2 < val q.2 ∧
    ∀ x ∈ Icc (val p.1) (val q.1), (val q.2-val p.2)*(-f x) < val q.1-val p.1

def ChainBound (f : ℝ → ℝ) (K c : ℝ) : Prop :=
  ∀ p q : Node, 0 < val p.1 → ReflTransGen (Edge f) p q →
    c * (val q.2-val p.2) ≤ log (val q.1/val p.1) + log K

variable {f g : ℝ → ℝ} {a b : ℝ} {K c : ℝ} {p q : Node}

theorem chain_time (hf : Continuous f) (hi : Inward f)
    (hp : 0 < val p.1) (h : ReflTransGen (Edge f) p q) :
    val p.1 ≤ val q.1 ∧ val q.2-val p.2 ≤ Time f (val p.1) (val q.1) := by
  induction h with
  | refl => simp [Time]
  | @tail y z _ h ih =>
    obtain ⟨hr,ht⟩ := ih
    obtain ⟨hy,_,hb⟩ := h
    have h1 := hp.trans_le hr
    have h2 := h1.trans hy
    refine ⟨hr.trans hy.le,?_⟩
    have hx (x : ℝ) (h : x ∈ Icc (val y.1) (val z.1)) :
        (val z.2-val y.2)/(val z.1-val y.1) ≤ (-f x)⁻¹ := by
      have hn := neg_pos.mpr (hi.neg (h1.trans_le h.1))
      rw [div_le_iff₀ (sub_pos.mpr hy),inv_mul_eq_div,le_div_iff₀ hn]
      exact (hb x h).le
    have hs := integral_mono_on hy.le intervalIntegrable_const (inv_int hf hi h1 h2) hx
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hy.ne')] at hs
    unfold Time at *
    rw [← integral_add_adjacent_intervals (inv_int hf hi hp h1) (inv_int hf hi h1 h2)]
    linarith

theorem Estimate.chain (h : Estimate f K c) (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hK : 0 < K) (hc : 0 < c) : ChainBound f K c := by
  intro p q hp hh
  obtain ⟨hle,ht⟩ := chain_time hf.continuous (h.inward hf h0 hc) hp hh
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans (h.time hf h0 hK hc _ _ hp hle)


theorem edge_approx {ε δ : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Icc a b, 0 < g x ∧ g x * (-f x) ≤ 1)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → dist (g x) (g y) < ε/2)
    (p : Node) (q : QCode) (ha : a ≤ val p.1) (hb : val q ≤ b)
    (hl : val p.1 < val q) (hd : val q-val p.1 < δ) :
    ∃ t, Edge f p (q,t) ∧ (∫ x in val p.1..val q, g x) - ε*(val q-val p.1) ≤ val t-val p.2 := by
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨y,hy,hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.le) (hg.mono hsub)
  have hpos := (hg' y (hsub hy)).1
  have hh : 0 < val q-val p.1 := sub_pos.mpr hl
  obtain ⟨t,ht,ht'⟩ := rational_between (show val p.2 + max 0 (g y-ε/2)*(val q-val p.1) <
    val p.2 + g y*(val q-val p.1) by
      gcongr
      exact max_lt hpos (sub_lt_self _ (by positivity)))
  have ht0 : 0 < val t - val p.2 := by
    linarith [mul_nonneg (le_max_left (0:ℝ) (g y-ε/2)) hh.le]
  refine ⟨t,⟨hl,sub_pos.mp ht0,fun x hx => ?_⟩,?_⟩
  · rcases le_or_gt (-f x) 0 with hn|hn
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht0.le hn) hh
    calc
      _ < g x * (val q-val p.1) * (-f x) := by
        apply mul_lt_mul_of_pos_right _ hn
        exact (show val t-val p.2 < g y*(val q-val p.1) by linarith).trans_le
          (mul_le_mul_of_nonneg_right (hy' hx) hh.le)
      _ = g x * (-f x) * (val q-val p.1) := by ring
      _ ≤ _ := mul_le_of_le_one_left hh.le (hg' x (hsub hx)).2
  · have hi : ∀ x ∈ Icc (val p.1) (val q), g x ≤ g y + ε/2 := by
      intro x hx
      have he := hu x (hsub hx) y (hsub hy) (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
      rw [Real.dist_eq,abs_lt] at he
      linarith [he.2]
    have hm := integral_mono_on (μ := volume) hl.le ((hg.mono hsub).intervalIntegrable_of_Icc hl.le)
      intervalIntegrable_const hi
    rw [intervalIntegral.integral_const,smul_eq_mul] at hm
    nlinarith only [hm,ht,mul_le_mul_of_nonneg_right (le_max_right 0 (g y-ε/2)) hh.le]

theorem chain_approx {ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ x ∈ Icc a b, 0 < g x ∧ g x * (-f x) ≤ 1)
    (p : Node) (q : QCode) (ha : a ≤ val p.1) (hb : val q ≤ b) (hl : val p.1 < val q) :
    ∃ t, ReflTransGen (Edge f) p (q,t) ∧
      (∫ x in val p.1..val q, g x) - ε*(val q-val p.1) ≤ val t-val p.2 := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((val q - val p.1)/δ) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing p q with
  | zero =>
    rw [pow_zero,one_mul] at hn
    obtain ⟨t,ht,ht'⟩ := edge_approx hε hg hg' hu p q ha hb hl hn
    exact ⟨t,.single ht,ht'⟩
  | succ n ih =>
    let u := mulQ (addQ p.1 q) (invQ (natQ 2))
    have he : val u = (val p.1+val q)/2 := by simp [u,div_eq_mul_inv]
    have hu1 : val p.1 < val u := by linarith
    have hu2 : val u < val q := by linarith
    rw [pow_succ] at hn
    obtain ⟨t,ht,h1⟩ := ih p u ha (hu2.le.trans hb) hu1 (by linarith)
    obtain ⟨v,hv,h2⟩ := ih (u,t) q (ha.trans hu1.le) hb hu2 (by dsimp; linarith)
    refine ⟨v,ht.trans hv,?_⟩
    dsimp only at h2
    rw [← integral_add_adjacent_intervals
      ((hg.mono (Icc_subset_Icc ha (hu2.le.trans hb))).intervalIntegrable_of_Icc hu1.le)
      ((hg.mono (Icc_subset_Icc (ha.trans hu1.le) hb)).intervalIntegrable_of_Icc hu2.le)]
    linarith

theorem ChainBound.integral_rat (h : ChainBound f K c) (hc : 0 < c)
    (l r : QCode) (hl : 0 < val l) (hlr : val l < val r)
    (hg : ContinuousOn g (Icc (val l) (val r)))
    (hg' : ∀ x ∈ Icc (val l) (val r), 0 < g x ∧ g x * (-f x) ≤ 1) :
    c * (∫ x in val l..val r, g x) ≤ log (val r/val l) + log K := by
  by_contra! hlt
  let d := c * (∫ x in val l..val r, g x) - (log (val r/val l) + log K)
  have hd : 0 < d := sub_pos.mpr hlt
  let ε := d/(2*c*(val r-val l))
  have he : 0 < ε := div_pos hd (mul_pos (by positivity) (sub_pos.mpr hlr))
  obtain ⟨t,ht,ht'⟩ := chain_approx he hg hg' (l,natQ 0) r le_rfl le_rfl hlr
  have hb := h _ _ hl ht
  have he' : ε * (val r-val l) * c = d / 2 := by
    have := sub_pos.mpr hlr
    unfold ε
    field_simp
  dsimp only at ht' hb
  unfold d at hd he'
  linarith [mul_le_mul_of_nonneg_right ht' hc.le]


private theorem at_end {u v : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ q : QCode, val q ∈ Ioo a b → u (val q) ≤ v (val q))
    (x : ℝ) (hx : x ∈ Icc a b) : u x ≤ v x := by
  by_contra! hbad
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp ((hu.sub hv) x hx)
    (u x-v x) (sub_pos.mpr hbad)
  obtain ⟨q,hl,hr⟩ := rational_between
    (show max a (x-δ) < min b (x+δ) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      exact ⟨⟨hab,by linarith [hx.1]⟩,by linarith [hx.2],by linarith⟩)
  obtain ⟨hl1,hl2⟩ := max_lt_iff.mp hl
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hr
  have hh := hc (show val q ∈ Icc a b from ⟨hl1.le,hr1.le⟩)
    (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hh
  dsimp at hh
  linarith [hh.1,h q ⟨hl1,hr1⟩]

theorem ChainBound.integral (h : ChainBound f K c) (hc : 0 < c) (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ x ∈ Icc a b, 0 < g x ∧ g x * (-f x) ≤ 1) :
    c * (∫ x in a..b, g x) ≤ log (b/a) + log K := by
  have hi := hg.integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le hab.le] at hi
  have hu := continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hab.le] at hu
  have hb := ha.trans hab
  refine at_end hab (continuousOn_const.mul hu)
    (((continuousOn_const.div continuousOn_id fun _ hx => (ha.trans_le hx.1).ne').log
      (fun _ hx => div_ne_zero hb.ne' (ha.trans_le hx.1).ne')).add continuousOn_const)
    (fun l hl => ?_) a (left_mem_Icc.mpr hab.le)
  have hl' := ha.trans hl.1
  have hi' := (hg.mono (Icc_subset_Icc hl.1.le (le_refl b))).integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le hl.2.le] at hi'
  have hu' := continuousOn_primitive_interval hi'
  rw [uIcc_of_le hl.2.le] at hu'
  refine at_end hl.2 (continuousOn_const.mul hu')
    (((continuousOn_id.div_const (val l)).log
      (fun _ hx => div_ne_zero (hl'.trans_le hx.1).ne' hl'.ne')).add continuousOn_const)
    (fun r hr => ?_) b (right_mem_Icc.mpr hl.2.le)
  have hs := Icc_subset_Icc hl.1.le hr.2.le
  exact h.integral_rat hc l r hl' hr.1 (hg.mono hs) (fun x hx => hg' x (hs hx))


theorem ChainBound.neg (h : ChainBound f K c) (hf : LocallyLipschitz f) (hc : 0 < c)
    (x : ℝ) (hx : 0 < x) : f x < 0 := by
  by_contra! hp
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := x) (b := x+1)) hf.locallyLipschitzOn
  let L := (C:ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨T,hT,hT'⟩ := exists_gt (max (0:ℝ) ((log ((x+1)/x)+log K)*L/c)) |>.imp
    fun _ hz => max_lt_iff.mp hz
  let a := x + exp (-T)
  have ha : x < a := lt_add_of_pos_right _ (exp_pos _)
  have hb : a < x+1 := add_lt_add_right (exp_lt_one_iff.mpr (neg_neg_of_pos hT)) _
  let g := fun y : ℝ => (y-x)⁻¹ / L
  have hy (y : ℝ) (h : y ∈ Icc a (x+1)) := sub_pos.mpr (ha.trans_le h.1)
  have hg : ContinuousOn g (Icc a (x+1)) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun _ h => (hy _ h).ne')).div_const _
  have he (y : ℝ) (hm : y ∈ Icc a (x+1)) : 0 < g y ∧ g y * (-f y) ≤ 1 := by
    have h1 := hy y hm
    have hu := hC.dist_le_mul y ⟨ha.le.trans hm.1,hm.2⟩ x ⟨le_rfl,by linarith⟩
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos h1] at hu
    unfold g
    refine ⟨by positivity,?_⟩
    have hh : -f y ≤ (y-x)*L := by
      unfold L
      linarith [neg_le_abs (f y-f x)]
    field_simp
    linarith
  have hm := h.integral hc (hx.trans ha) hb hg he
  have hi := hg.integrableOn_Icc (μ := volume)
  rw [← uIcc_of_le hb.le] at hi
  have hd (y : ℝ) (h : y ∈ uIcc a (x+1)) :
      HasDerivAt (fun s => log (s-x)/L) (g y) y := by
    rw [uIcc_of_le hb.le] at h
    simpa [g] using (((hasDerivAt_id' y).sub_const x).log (hy y h).ne').div_const L
  rw [integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable_of_Icc hb.le)] at hm
  have he' : a-x = exp (-T) := add_sub_cancel_left _ _
  rw [he',Real.log_exp,add_sub_cancel_left,Real.log_one,zero_div,neg_div,zero_sub,neg_neg] at hm
  have hh := Real.log_le_log (div_pos (by positivity) (hx.trans ha)) (show (x+1)/a ≤ (x+1)/x by gcongr)
  rw [div_lt_iff₀ hc] at hT'
  rw [← mul_div_assoc,div_le_iff₀ hL] at hm
  nlinarith only [hT',hm,mul_le_mul_of_nonneg_right hh hL.le]


theorem ChainBound.time (h : ChainBound f K c) (hf : LocallyLipschitz f)
    (hK : 1 ≤ K) (hc : 0 < c) : TimeBound f K c := by
  intro a b ha hab
  rcases hab.eq_or_lt with h'|h'
  · subst b
    simpa [Time,div_self ha.ne'] using log_nonneg hK
  have hn (x : ℝ) (hx : x ∈ Icc a b) : 0 < -f x := neg_pos.mpr (h.neg hf hc _ (ha.trans_le hx.1))
  exact h.integral hc ha h' (hf.continuous.neg.continuousOn.inv₀ (fun x hx => (hn x hx).ne'))
    (fun x hx => ⟨inv_pos.mpr (hn x hx),le_of_eq (inv_mul_cancel₀ (hn x hx).ne')⟩)

theorem estimate_iff_chains (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hK : 1 ≤ K) (hc : 0 < c) :
    Estimate f K c ↔ ChainBound f K c ∧ ChainBound (reflectField f) K c := by
  have hk := zero_lt_one.trans_le hK
  have hr := locallyLipschitz_reflectField hf
  refine ⟨fun h => ⟨h.chain hf h0 hk hc,h.reflect.chain hr (by simp [reflectField,h0]) hk hc⟩,
    fun ⟨p,n⟩ => estimate_of_time hf h0 ?_ hk (p.time hf hK hc) (n.time hr hK hc)⟩
  intro x hx
  rcases hx.lt_or_gt with hx|hx
  · have hh := n.neg hr hc _ (neg_pos.mpr hx)
    simp [reflectField] at hh
    exact mul_neg_of_neg_of_pos hx hh
  · exact mul_neg_of_pos_of_neg hx (p.neg hf hc _ hx)

end Rates
