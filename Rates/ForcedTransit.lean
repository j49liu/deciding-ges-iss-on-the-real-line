import Rates.Chains

/-!
# Clipping and halving times

The finite rational chains give the exact clipped-integral criterion.
Each edge admits a sufficiently large clipping parameter and a single
parameter works for the entire finite chain.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Real Set Filter Relation MeasureTheory intervalIntegral
open scoped Topology

variable {f : ℝ → ℝ} {K c T a b : ℝ} {p q : Node} {k : ℕ}

def clipped (f : ℝ → ℝ) (k : ℕ) (r : ℝ) := (max (-f r) (1/k))⁻¹

def ClippedBound (f : ℝ → ℝ) (K c : ℝ) : Prop :=
  ∀ a b : QCode, 0 < val a → val a < val b → ∀ k : ℕ, 1 ≤ k →
    c * (∫ r in val a..val b, clipped f k r) ≤ log (K * val b / val a)

theorem clipped_pos (f : ℝ → ℝ) (hk : 1 ≤ k) (r : ℝ) : 0 < clipped f k r := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  exact inv_pos.mpr ((one_div_pos.mpr h).trans_le (le_max_right _ _))

theorem clipped_cont (hf : Continuous f) (hk : 1 ≤ k) : Continuous (clipped f k) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  exact (hf.neg.max continuous_const).inv₀ fun _ =>
    ((one_div_pos.mpr h).trans_le (le_max_right _ _)).ne'

theorem ChainBound.clipped (h : ChainBound f K c) (hf : Continuous f)
    (hK : 0 < K) (hc : 0 < c) : ClippedBound f K c := by
  intro a b ha hab k hk
  have hb := ha.trans hab
  rw [mul_div_assoc, mul_comm K, log_mul (by positivity) hK.ne']
  apply h.integral hc ha hab (clipped_cont hf hk).continuousOn
  intro x _
  have hp := clipped_pos f hk x
  refine ⟨hp, ?_⟩
  unfold Rates.clipped at hp ⊢
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le).trans
    (inv_mul_cancel₀ (inv_pos.mp hp).ne').le

private theorem edge_clipped (h : Edge f p q) (hf : Continuous f) :
    ∀ᶠ k : ℕ in atTop, val q.2 - val p.2 ≤ ∫ r in val p.1..val q.1, clipped f k r := by
  obtain ⟨hr,ht,hs⟩ := h
  have hd := sub_pos.mpr hr
  have hw := sub_pos.mpr ht
  let g := (val q.2 - val p.2)/(val q.1 - val p.1)
  obtain ⟨m,hm⟩ := exists_nat_gt g
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with k hk hk'
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk'
  have hg : ∀ r ∈ Icc (val p.1) (val q.1), g ≤ clipped f k r := by
    intro r hr'
    rw [clipped, ← one_div, le_div_iff₀ (inv_pos.mp (clipped_pos f hk' r))]
    rcases le_total (-f r) (1/(k:ℝ)) with hle|hle
    · rw [max_eq_right hle, mul_one_div,div_le_one hk0]
      exact hm.le.trans (Nat.cast_le.mpr hk)
    · rw [max_eq_left hle]
      unfold g
      rw [div_mul_eq_mul_div,div_le_iff₀ hd,one_mul]
      exact (hs r hr').le
  have hb := integral_mono_on (μ := volume) hr.le intervalIntegrable_const
    ((clipped_cont hf hk').intervalIntegrable _ _) hg
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  simpa only [g,mul_div_cancel₀ _ hd.ne'] using hb

private theorem chain_clipped (h : ReflTransGen (Edge f) p q) (hf : Continuous f) :
    val p.1 ≤ val q.1 ∧
    ∀ᶠ k : ℕ in atTop, val q.2 - val p.2 ≤ ∫ r in val p.1..val q.1, clipped f k r := by
  induction h with
  | refl => simp
  | @tail y z _ hyz ih =>
    refine ⟨ih.1.trans hyz.1.le, ?_⟩
    filter_upwards [ih.2, edge_clipped hyz hf, eventually_ge_atTop 1] with k h1 h2 hk
    have hi := clipped_cont hf hk
    rw [← integral_add_adjacent_intervals (hi.intervalIntegrable (val p.1) (val y.1))
      (hi.intervalIntegrable (val y.1) (val z.1))]
    linarith

theorem ClippedBound.chain (h : ClippedBound f K c) (hf : Continuous f)
    (hK : 1 ≤ K) (hc : 0 < c) : ChainBound f K c := by
  intro p q hp hpath
  obtain ⟨hle,hclip⟩ := chain_clipped hpath hf
  obtain ⟨k,hk,hk'⟩ := (hclip.and (eventually_ge_atTop 1)).exists
  rcases hle.eq_or_lt with he|hlt
  · rw [he,integral_same] at hk
    rw [← he,div_self hp.ne',log_one,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le hk).trans (log_nonneg hK)
  · have hx := h _ _ hp hlt k hk'
    rw [mul_div_assoc,mul_comm K,log_mul (div_pos (hp.trans hlt) hp).ne'
      (zero_lt_one.trans_le hK).ne'] at hx
    exact (mul_le_mul_of_nonneg_left hk hc.le).trans hx

theorem estimate_iff_clipped (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hK : 1 ≤ K) (hc : 0 < c) :
    Estimate f K c ↔ ClippedBound f K c ∧ ClippedBound (reflectField f) K c := by
  rw [estimate_iff_chains hf h0 hK hc]
  have hr := (locallyLipschitz_reflectField hf).continuous
  have hk := zero_lt_one.trans_le hK
  exact and_congr ⟨fun h => h.clipped hf.continuous hk hc,fun h => h.chain hf.continuous hK hc⟩
    ⟨fun h => h.clipped hr hk hc,fun h => h.chain hr hK hc⟩


theorem estimate_iff_time (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hK : 1 ≤ K) (hc : 0 < c) :
    Estimate f K c ↔ TimeBound f K c ∧ TimeBound (reflectField f) K c := by
  have hk := zero_lt_one.trans_le hK
  exact ⟨fun h => ⟨h.time hf h0 hk hc,
      h.reflect.time (locallyLipschitz_reflectField hf) (by simp [reflectField,h0]) hk hc⟩,
    fun h => estimate_of_time hf h0 hi hk h.1 h.2⟩

def Halving (f : ℝ → ℝ) (T : ℝ) := ∀ b : ℝ, 0 < b → Time f (b/2) b ≤ T

theorem TimeBound.halving (h : TimeBound f K c) (hK : 1 ≤ K) (hc : 0 < c) :
    Halving f (log (2*K)/c) := by
  intro b hb
  have hk := zero_lt_one.trans_le hK
  have h' := h (b/2) b (by positivity) (by linarith)
  rw [show b/(b/2) = 2 by field_simp] at h'
  rw [le_div_iff₀ hc,log_mul (by norm_num) hk.ne',mul_comm]
  exact h'

private theorem split_time (hf : Continuous f) (hi : Inward f)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    Time f a T + Time f T b = Time f a b :=
  integral_add_adjacent_intervals (inv_int hf hi ha ht) (inv_int hf hi ht hb)

private theorem half_step (hf : Continuous f) (hi : Inward f) (hT : 0 < T)
    (h : Halving f T) (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 2*a) :
    log 2 / T * Time f a b ≤ log (b/a) + log 2 := by
  have hb := ha.trans_le hab
  have hs := split_time hf hi (half_pos hb) hb ha
  have hn : 0 ≤ Time f (b/2) a :=
    integral_nonneg (by linarith) fun _ hx =>
      (inv_pos.mpr (neg_pos.mpr (hi.neg ((half_pos hb).trans_le hx.1)))).le
  have hle : Time f a b ≤ T := by linarith [h b hb]
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  exact (mul_le_mul_of_nonneg_left hle (div_pos hlog hT).le).trans
    (by
      rw [div_mul_cancel₀ _ hT.ne']
      exact le_add_of_nonneg_left (log_nonneg ((one_le_div ha).mpr hab)))

theorem Halving.time (h : Halving f T) (hf : Continuous f) (hi : Inward f) (hT : 0 < T) :
    TimeBound f 2 (log 2 / T) := by
  intro a b ha hab
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ ha] at hn
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hn
    exact half_step hf hi hT h ha hab (by linarith)
  | succ n ih =>
    rcases le_total b (2*a) with hle|hle
    · exact half_step hf hi hT h ha hab hle
    rw [pow_succ] at hn
    have hb := ha.trans_le hab
    have hhalf := ih (b := b/2) (by linarith) (by linarith)
    have hother := mul_le_mul_of_nonneg_left (h b hb)
      (div_pos (log_pos (by norm_num : (1:ℝ)<2)) hT).le
    rw [div_mul_cancel₀ _ hT.ne'] at hother
    have he : b/a = (b/2/a)*2 := by ring
    rw [he, log_mul (by positivity) (by norm_num), ← split_time hf hi ha hb (half_pos hb)]
    linarith

theorem estimate_of_halving (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hT : 0 < T) (hp : Halving f T) (hn : Halving (reflectField f) T) :
    Estimate f 2 (log 2 / T) :=
  estimate_of_time hf h0 hi zero_lt_two (hp.time hf.continuous hi hT)
    (hn.time (locallyLipschitz_reflectField hf).continuous hi.reflect hT)

theorem ges_iff_halving (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f) :
    GES f ↔ ∃ T : ℝ, 0 < T ∧ Halving f T ∧ Halving (reflectField f) T := by
  constructor
  · rintro ⟨K,c,hK,hc,he⟩
    obtain ⟨hp,hn⟩ := (estimate_iff_time hf h0 hi hK hc).mp he
    exact ⟨_,div_pos (log_pos (by linarith : 1 < 2*K)) hc,hp.halving hK hc,hn.halving hK hc⟩
  · rintro ⟨T,hT,hp,hn⟩
    exact ⟨2,_,by norm_num,div_pos (log_pos (by norm_num)) hT,
      estimate_of_halving hf h0 hi hT hp hn⟩

end Rates
