import Rates.ForcedThreshold

/-! # A strictly increasing minorant of the inward speed

The minimum over the tail inherits the local Lipschitz bound on each
bounded interval. Multiplication by r / (1 + r) gives strict increase.
We extend the minorant by the identity on the negative half-line to
use the inverse order isomorphism of the real line.
-/

noncomputable section
namespace Rates
open Set Filter Scalar Real
open scoped Topology NNReal

variable {p f : ℝ → ℝ} {r s : ℝ}

private def tailMin (p : ℝ → ℝ) (r : ℝ) := sInf (p '' Ici r)

private theorem tailMin_attained (hp : Continuous p) (htop : Tendsto p atTop atTop) (r : ℝ) :
    ∃ x ≥ r, tailMin p r = p x ∧ ∀ y ≥ r, p x ≤ p y := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (htop.eventually (eventually_ge_atTop (p r)))
  let M := max r R
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc r M).Nonempty from ⟨r,le_rfl,le_max_left _ _⟩) hp.continuousOn
  have hleast (y : ℝ) (hy : r ≤ y) : p x ≤ p y := by
    rcases le_total y M with h|h
    · exact hmin ⟨hy,h⟩
    · exact (hmin (left_mem_Icc.mpr (le_max_left _ _))).trans (hR y ((le_max_right _ _).trans h))
  have isLeast : IsLeast (p '' Ici r) (p x) :=
    ⟨⟨x,hx.1,rfl⟩, fun _ ⟨y,hy,e⟩ => e ▸ hleast y hy⟩
  exact ⟨x,hx.1,isLeast.csInf_eq,hleast⟩

private theorem tailMin_le (hp : Continuous p) (htop : Tendsto p atTop atTop) (h : r ≤ s) :
    tailMin p r ≤ p s := by
  obtain ⟨x,_,he,hmin⟩ := tailMin_attained hp htop r
  exact he.le.trans (hmin s h)

private theorem tailMin_mono (hp : Continuous p) (htop : Tendsto p atTop atTop) :
    Monotone (tailMin p) := by
  intro r s hrs
  obtain ⟨x,hx,he,_⟩ := tailMin_attained hp htop s
  rw [he]
  exact tailMin_le hp htop (hrs.trans hx)

private theorem tailMin_cont (hp : LocallyLipschitz p) (htop : Tendsto p atTop atTop) :
    Continuous (tailMin p) := by
  have mono := tailMin_mono hp.continuous htop
  suffices LocallyLipschitz (tailMin p) from this.continuous
  intro a
  let S := Icc (a-1) (a+1)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact S from isCompact_Icc) hp.locallyLipschitzOn
  have hbound (r : ℝ) (hr : r ∈ S) (s : ℝ) (hs : s ∈ S) (hrs : r ≤ s) :
      dist (tailMin p r) (tailMin p s) ≤ K * dist r s := by
    obtain ⟨x,hx,he,_⟩ := tailMin_attained hp.continuous htop r
    rcases le_total x s with hxs|hxs
    · have h := hK.dist_le_mul s hs x ⟨hr.1.trans hx,hxs.trans hs.2⟩
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxs)] at h
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono hrs)),he,
        dist_comm r s, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact (sub_le_sub (tailMin_le hp.continuous htop (le_refl s)) le_rfl).trans
        (((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left
          (sub_le_sub_left hx s) K.coe_nonneg))
    · have hcontra : tailMin p s ≤ tailMin p r :=
        (tailMin_le hp.continuous htop hxs).trans he.ge
      rw [le_antisymm (mono hrs) hcontra, dist_self]
      exact mul_nonneg K.coe_nonneg dist_nonneg
  refine ⟨K, S, Icc_mem_nhds (by linarith) (by linarith), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro r hr s hs
  rcases le_total r s with h|h
  · exact hbound r hr s hs h
  · rw [dist_comm,dist_comm r s]
    exact hbound s hs r hr h


private theorem minorant (hp : LocallyLipschitz p) (hp0 : ∀ r ≤ 0, p r = 0)
    (hpos : ∀ r, 0 < r → 0 < p r) (htop : Tendsto p atTop atTop) :
    ∃ α : ℝ ≃o ℝ, α 0 = 0 ∧ ∀ r : ℝ, 0 ≤ r → α r ≤ p r := by
  have hc := hp.continuous
  have hm := tailMin_mono hc htop
  have hmin (r : ℝ) : 0 ≤ tailMin p r := by
    obtain ⟨s,_,he,_⟩ := tailMin_attained hc htop r
    rw [he]
    exact (le_or_gt s 0).elim (fun h => (hp0 s h).ge) (fun h => (hpos s h).le)
  have hminpos (r : ℝ) (hr : 0 < r) : 0 < tailMin p r := by
    obtain ⟨s,hs,he,_⟩ := tailMin_attained hc htop r
    rw [he]
    exact hpos s (hr.trans_le hs)
  let a (r : ℝ) := min 0 r + (r / (1+|r|)) * tailMin p r
  have hneg (r : ℝ) (hr : r ≤ 0) : a r = r := by
    have h : tailMin p r = 0 :=
      le_antisymm ((tailMin_le hc htop (le_refl r)).trans (hp0 _ hr).le) (hmin r)
    simp [a, min_eq_right hr, h]
  have hnonneg (r : ℝ) (hr : 0 ≤ r) : a r = (r / (1+r)) * tailMin p r := by
    simp [a, min_eq_left hr, abs_of_nonneg hr]
  have hstrict : StrictMono a := by
    intro r s hrs
    by_cases hs : s ≤ 0
    · simpa only [hneg _ (hrs.le.trans hs), hneg _ hs] using hrs
    have hs' := lt_of_not_ge hs
    rw [hnonneg _ hs'.le]
    rcases le_total r 0 with hr|hr
    · exact (hneg r hr).le.trans_lt (hr.trans_lt
        (mul_pos (div_pos hs' (by linarith)) (hminpos s hs')))
    rw [hnonneg _ hr]
    have hlt : r / (1+r) < s / (1+s) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 1+r) (by linarith : 0 < 1+s)]
      linarith
    exact (mul_le_mul_of_nonneg_left (hm hrs.le) (by positivity : 0 ≤ r/(1+r))).trans_lt
      (mul_lt_mul_of_pos_right hlt (hminpos s hs'))
  have hac : Continuous a := by
    have ht := tailMin_cont hp htop
    exact (continuous_const.min continuous_id').add
      ((continuous_id'.div (continuous_const.add continuous_id'.abs)
        (fun r => by change 1 + |r| ≠ 0; positivity)).mul ht)
  have hat : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨R,hR⟩ := eventually_atTop.1 (htop.eventually (eventually_ge_atTop (2*b)))
    filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    rw [hnonneg _ (by linarith)]
    obtain ⟨s,hs,he,_⟩ := tailMin_attained hc htop r
    have hhalf : 1/2 ≤ r/(1+r) := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by linarith : 0 < 1+r)]
      linarith
    have hbound : 2*b ≤ tailMin p r := (hR s (hr.trans hs)).trans he.ge
    exact le_trans (by linarith : b ≤ 1/2 * tailMin p r)
      (mul_le_mul_of_nonneg_right hhalf (hmin r))
  have hab : Tendsto a atBot atBot :=
    tendsto_id.congr' ((eventually_le_atBot (0 : ℝ)).mono fun r hr => (hneg _ hr).symm)
  refine ⟨StrictMono.orderIsoOfSurjective a hstrict (hac.surjective hat hab), hneg 0 le_rfl,
    fun r hr => ?_⟩
  change a r ≤ p r
  rw [hnonneg _ hr]
  have hle : r/(1+r) ≤ 1 := by rw [div_le_one (by linarith : 0 < 1+r)]; linarith
  exact (mul_le_of_le_one_left (hmin r) hle).trans (tailMin_le hc htop le_rfl)


theorem exists_threshold (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hi : Inward f)
    (hp : ProperForce f) :
    ∃ γ, KInf γ ∧ ∀ U : ℝ, 0 ≤ U → ∀ x : ℝ, γ U ≤ |x| → 2 * U ≤ |f x| := by
  let p (r : ℝ) := min (-f (max 0 r)) (f (-(max 0 r)))
  have hL : LocallyLipschitz (fun r : ℝ => max 0 r) := (LocallyLipschitz.const 0).max LocallyLipschitz.id
  have hpl : LocallyLipschitz p := (hf.comp hL).neg.min (hf.comp hL.neg)
  have hp0 (r : ℝ) (hr : r ≤ 0) : p r = 0 := by simp [p, max_eq_left hr, h0]
  have hpos (r : ℝ) (hr : 0 < r) : 0 < p r := by
    simpa [p, max_eq_right hr.le, reflectField] using
      lt_min (neg_pos.mpr (hi.neg hr)) (neg_pos.mpr (hi.reflect.neg hr))
  have heq (r : ℝ) (hr : 0 ≤ r) : p r = min |f r| |f (-r)| := by
    simp only [p, max_eq_right hr, abs_of_nonpos (hi.nonpos h0 hr),
      abs_of_nonneg (hi.nonneg h0 (neg_nonpos.mpr hr))]
  have htop : Tendsto p atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨M,hM⟩ := exists_nat_gt b
    obtain ⟨R,hR⟩ := hp M
    filter_upwards [eventually_ge_atTop (R : ℝ)] with r hr
    rw [heq r ((Nat.cast_nonneg R).trans hr)]
    exact hM.le.trans (le_min (hR r (hr.trans (le_abs_self _)))
      (hR (-r) (by rw [abs_neg]; exact hr.trans (le_abs_self _))))
  obtain ⟨α, ha, hb⟩ := minorant hpl hp0 hpos htop
  refine ⟨fun U => α.symm (2*U), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [ha] using α.symm_apply_apply 0
  · exact (α.symm.continuous.comp (continuous_const.mul continuous_id')).continuousOn
  · exact (α.symm.strictMono.comp (strictMono_id.const_mul zero_lt_two)).strictMonoOn _
  · exact α.symm.tendsto_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  · intro U _ x hx
    have hax := α.monotone hx
    rw [α.apply_symm_apply] at hax
    refine hax.trans ((hb |x| (abs_nonneg x)).trans ?_)
    rw [heq _ (abs_nonneg x)]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact min_le_left _ _
    · rw [abs_of_nonpos h, neg_neg]
      exact min_le_right _ _

theorem iss_iff (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    ISS f ↔ Inward f ∧ ProperForce f := by
  constructor
  · rintro ⟨_, hg⟩
    exact ⟨hg.inward hf h0, hg.proper⟩
  · rintro ⟨hi,hp⟩
    obtain ⟨γ, hg, h⟩ := exists_threshold hf h0 hi hp
    exact ⟨γ, gain_of_threshold hf h0 hi hg h⟩

end Rates
