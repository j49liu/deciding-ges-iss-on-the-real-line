import Scalar.PhaseBasic

/-!
# Stability and attraction from signs of the vector field

This file proves the phase-line criteria in Lemma 2.1. All results use
the trajectory definitions in `PhaseBasic`. Forward existence is included
both in stability and in basin membership.
-/

open Filter Set
open scoped Topology

namespace Scalar

variable {f : ℝ → ℝ} {x a b t s : ℝ} {γ : ℝ → ℝ}

@[simp] theorem reflectField_twice (f : ℝ → ℝ) :
    reflectField (reflectField f) = f := by
  funext x
  simp [reflectField]

theorem LS.reflect (h : LS f) : LS (reflectField f) := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨⟨γ, hγ⟩, hb⟩ := hstab (-x) (by simpa using hx)
  refine ⟨⟨-γ, by simpa using hγ.reflect⟩, fun η hη t ht ↦ ?_⟩
  have hη' : Trajectory f (-x) (-η) := by simpa using hη.reflect
  simpa using hb _ hη' t ht

theorem mem_basin_reflect (h : x ∈ Basin f) : -x ∈ Basin (reflectField f) := by
  obtain ⟨γ, hγ, hl⟩ := h
  have hn := hl.neg
  rw [neg_zero] at hn
  exact ⟨-γ, hγ.reflect, hn⟩

theorem mem_basin_reflect_iff : -x ∈ Basin (reflectField f) ↔ x ∈ Basin f :=
  ⟨fun h ↦ by simpa using mem_basin_reflect h, mem_basin_reflect⟩

theorem Trajectory.tendsto_of_mem_basin (hγ : Trajectory f x γ)
    (hf : LocallyLipschitz f) (hx : x ∈ Basin f) : Tendsto γ atTop (𝓝 0) := by
  obtain ⟨η, hη, ht⟩ := hx
  exact ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ hη.unique hγ hf hu)

/-- A forward trajectory cannot stay forever in a compact interval
on which the velocity is strictly positive. -/
theorem Trajectory.escape_pos (hγ : Trajectory f x γ) (hf : Continuous f)
    (hp : ∀ u ∈ Icc a b, 0 < f u) : ¬ ∀ t, 0 ≤ t → γ t ∈ Icc a b := by
  intro hstay
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨γ 0, hstay _ le_rfl⟩ hf.continuousOn
  have hcpos := hp c hc
  obtain ⟨T, hT⟩ := exists_gt (max 0 ((b - γ 0) / f c))
  have hTpos := (max_lt_iff.mp hT).1
  have hTlarge := (div_lt_iff₀ hcpos).mp (max_lt_iff.mp hT).2
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt γ (f (γ t)) t :=
    fun t ht ↦ (hγ.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope γ hTpos
    (hγ.2.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hd t ht.1).differentiableAt.differentiableWithinAt)
  rw [(hd u hu.1).deriv, sub_zero] at hu'
  have hcompare : f c ≤ f (γ u) := hmin (hstay u hu.1.le)
  rw [hu', le_div_iff₀ hTpos] at hcompare
  linarith [(hstay T hTpos.le).2]

theorem Trajectory.escape_neg (hγ : Trajectory f x γ) (hf : Continuous f)
    (hp : ∀ u ∈ Icc a b, f u < 0) : ¬ ∀ t, 0 ≤ t → γ t ∈ Icc a b := by
  intro hstay
  apply hγ.reflect.escape_pos (a := -b) (b := -a) (by unfold reflectField; fun_prop)
  · intro u hu
    have h : -u ∈ Icc a b := ⟨le_neg.mpr hu.2, neg_le.mpr hu.1⟩
    exact neg_pos.mpr (hp _ h)
  · intro t ht
    exact ⟨neg_le_neg (hstay _ ht).2, neg_le_neg (hstay _ ht).1⟩

private theorem right_barrier (hf : LocallyLipschitz f) (h : LS f) (ε : ℝ)
    (hε : 0 < ε) : ∃ b : ℝ, 0 < b ∧ b < ε ∧ f b ≤ 0 := by
  by_contra! hpos
  obtain ⟨δ, hδ, hstab⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hδ (half_pos hε))
  obtain ⟨⟨γ, hγ⟩, hb⟩ := hstab x ((abs_of_pos hx).symm ▸ (lt_min_iff.mp hx').1)
  have hxε := (lt_min_iff.mp hx').2
  refine hγ.escape_pos hf.continuous (a := x) (b := ε / 2) ?_ ?_
  · exact fun y hy ↦ hpos y (hx.trans_le hy.1) (hy.2.trans_lt (half_lt_self hε))
  · intro t ht
    exact ⟨hγ.lower hf (hpos x hx (hxε.trans (half_lt_self hε))).le le_rfl hγ.1.ge ht,
      (le_abs_self _).trans (hb _ hγ t ht).le⟩

/-- Lemma 2.1(i). Arbitrarily small trapping intervals characterize LS. -/
theorem ls_iff (hf : LocallyLipschitz f) (_h0 : f 0 = 0) :
    LS f ↔ ∀ ε : ℝ, 0 < ε →
      (∃ a : ℝ, -ε < a ∧ a < 0 ∧ 0 ≤ f a) ∧
      (∃ b : ℝ, 0 < b ∧ b < ε ∧ f b ≤ 0) := by
  constructor
  · intro h ε hε
    obtain ⟨b,hb,hbε,hb'⟩ := right_barrier (locallyLipschitz_reflectField hf) h.reflect ε hε
    exact ⟨⟨-b, neg_lt_neg hbε, neg_neg_of_pos hb, neg_nonpos.mp hb'⟩,
      right_barrier hf h ε hε⟩
  · intro h ε hε
    obtain ⟨⟨a,haε,ha,ha'⟩, ⟨b,hb,hbε,hb'⟩⟩ := h ε hε
    refine ⟨min (-a) b, lt_min (neg_pos.mpr ha) hb, fun x hx ↦ ?_⟩
    have hxa := (abs_lt.mp (lt_min_iff.mp hx).1).1
    have hxb := (abs_lt.mp (lt_min_iff.mp hx).2).2
    have hx' : x ∈ Icc a b := ⟨by simpa using hxa.le, hxb.le⟩
    refine ⟨exists_trajectory_of_trap hf ha' hb' hx', fun γ hγ t ht ↦ ?_⟩
    have hyt := hγ.confined hf ha' hb' hx' ht
    exact abs_lt.mpr ⟨haε.trans_le hyt.1, hyt.2.trans_lt hbε⟩

theorem zero_mem_basin (_hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    0 ∈ Basin f :=
  ⟨fun _ ↦ 0, constant_trajectory h0, tendsto_const_nhds⟩

/-- Attraction on the positive half-line including the starting point. -/
theorem mem_basin_iff_pos (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hx : 0 < x) :
    x ∈ Basin f ↔ ∀ y : ℝ, 0 < y → y ≤ x → f y < 0 := by
  constructor
  · rintro ⟨γ, hγ, hl⟩ y hy hyx
    by_contra! h
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hl.eventually_lt_const hy)).exists
    exact ht'.not_ge (hγ.lower hf h le_rfl (hyx.trans hγ.1.ge) ht)
  · intro h
    have hnonpos := (h x hx le_rfl).le
    obtain ⟨γ, hγ⟩ := exists_trajectory_of_trap hf h0.ge hnonpos (right_mem_Icc.mpr hx.le)
    have hbounds : ∀ t, 0 ≤ t → γ t ∈ Icc 0 x :=
      fun _ ht ↦ hγ.confined hf h0.ge hnonpos (right_mem_Icc.mpr hx.le) ht
    refine ⟨γ, hγ, tendsto_order.mpr ⟨?_, ?_⟩⟩
    · exact fun y hy ↦ (eventually_ge_atTop 0).mono fun t ht ↦ hy.trans_le (hbounds t ht).1
    · intro ε hε
      obtain ⟨u, hu, hux⟩ := exists_between (lt_min hε hx)
      obtain ⟨huε, hux⟩ := lt_min_iff.mp hux
      have hhit : ∃ s, 0 ≤ s ∧ γ s < u := by
        by_contra! hstay
        exact hγ.escape_neg hf.continuous (a := u) (b := x)
          (fun y hy ↦ h y (hu.trans_le hy.1) hy.2)
          (fun t ht ↦ ⟨hstay t ht, (hbounds t ht).2⟩)
      obtain ⟨s, hs, hs'⟩ := hhit
      exact (eventually_ge_atTop s).mono fun t ht ↦
        (hγ.upper hf (h u hu hux.le).le hs hs'.le ht).trans_lt huε

theorem mem_basin_iff_neg (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hx : x < 0) :
    x ∈ Basin f ↔ ∀ y : ℝ, x ≤ y → y < 0 → 0 < f y := by
  rw [← mem_basin_reflect_iff, mem_basin_iff_pos (locallyLipschitz_reflectField hf)
    (by simp [reflectField, h0]) (neg_pos.mpr hx)]
  constructor
  · intro h y hxy hy
    simpa [reflectField] using h (-y) (neg_pos.mpr hy) (neg_le_neg hxy)
  · intro h y hy hyx
    exact neg_neg_of_pos (h (-y) (le_neg.mpr hyx) (neg_neg_of_pos hy))

theorem sign_of_mem_basin (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hx : x ∈ Basin f) (hn : x ≠ 0) : x * f x < 0 := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact mul_neg_of_neg_of_pos h ((mem_basin_iff_neg hf h0 h).mp hx _ le_rfl h)
  · exact mul_neg_of_pos_of_neg h ((mem_basin_iff_pos hf h0 h).mp hx _ h le_rfl)

/-- The strict sign on a symmetric punctured interval suffices for an
inner basin estimate on its closure, including both endpoints. -/
theorem mem_basin_of_sign (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hs : ∀ y : ℝ, y ≠ 0 → |y| ≤ |x| → y * f y < 0) : x ∈ Basin f := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (mem_basin_iff_neg hf h0 hx).mpr
    intro y hyx hy
    have h := hs y hy.ne (by rw [abs_of_neg hy, abs_of_neg hx]; exact neg_le_neg hyx)
    exact pos_of_mul_neg_right h hy.le
  · exact zero_mem_basin hf h0
  · apply (mem_basin_iff_pos hf h0 hx).mpr
    intro y hy hyx
    have h := hs y hy.ne' (by rw [abs_of_pos hy, abs_of_pos hx]; exact hyx)
    exact neg_of_mul_neg_right h hy.le

/-- Attraction of a neighborhood already implies stability on the line. -/
theorem ls_of_basin_nhds (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (h : ∀ x : ℝ, |x| < r → x ∈ Basin f) : LS f := by
  apply (ls_iff hf h0).mpr
  intro ε hε
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hr hε)
  obtain ⟨hbr, hbε⟩ := lt_min_iff.mp hb'
  have ha : -b ∈ Basin f := h _ (by simpa [abs_of_pos hb] using hbr)
  have hbmem : b ∈ Basin f := h _ (by rwa [abs_of_pos hb])
  have han := neg_neg_of_pos hb
  exact ⟨⟨-b, neg_lt_neg hbε, han, ((mem_basin_iff_neg hf h0 han).mp ha _ le_rfl han).le⟩,
    ⟨b, hb, hbε, ((mem_basin_iff_pos hf h0 hb).mp hbmem _ hb le_rfl).le⟩⟩

/-- Lemma 2.1(ii). The strict sign must hold throughout a punctured neighborhood. -/
theorem las_iff (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    LAS f ↔ ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ 0 → |x| < r → x * f x < 0 := by
  constructor
  · rintro ⟨_, r, hr, h⟩
    exact ⟨r, hr, fun x hne hx ↦ sign_of_mem_basin hf h0 (h x hx) hne⟩
  · rintro ⟨r, hr, h⟩
    have hi : ∀ x : ℝ, |x| < r → x ∈ Basin f := fun x hx ↦
      mem_basin_of_sign hf h0 (fun y hy hyx ↦ h y hy (hyx.trans_lt hx))
    exact ⟨ls_of_basin_nhds hf h0 hr hi, r, hr, hi⟩

/-- Lemma 2.1(iii). The global sign test includes forward existence. -/
theorem gas_iff (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    GAS f ↔ ∀ x : ℝ, x ≠ 0 → x * f x < 0 := by
  constructor
  · exact fun h x hn ↦ sign_of_mem_basin hf h0 (h.2 x) hn
  · intro h
    have hb : ∀ x : ℝ, x ∈ Basin f :=
      fun _ ↦ mem_basin_of_sign hf h0 (fun y hy _ ↦ h y hy)
    exact ⟨ls_of_basin_nhds hf h0 zero_lt_one (fun x _ ↦ hb x), hb⟩

/-- In the absence of intervening zeros, a weak barrier below x forces
the strict inward sign at x. -/
private theorem neg_of_barrier (hf : Continuous f) (_hx : 0 < x)
    (hz : ∀ y, 0 < y → y ≤ x → f y ≠ 0) (h : ∃ b, 0 < b ∧ b < x ∧ f b ≤ 0) :
    f x < 0 := by
  obtain ⟨b,hb,hbx,hb'⟩ := h
  by_contra! hpos
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hbx.le hf.continuousOn
    (show 0 ∈ Icc (f b) (f x) from ⟨hb', hpos⟩)
  exact hz _ (hb.trans_le hy.1) hy.2 hy'

theorem ls_iff_las_of_isolated (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hi : Isolated f) : LS f ↔ LAS f := by
  obtain ⟨r,hr,hz⟩ := hi
  refine ⟨?_, fun h ↦ h.1⟩
  intro h
  apply (las_iff hf h0).mpr
  refine ⟨r,hr,fun x hx hxr ↦ ?_⟩
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [abs_of_neg hn] at hxr
    have hrf := locallyLipschitz_reflectField hf
    have hneg := neg_of_barrier hrf.continuous (neg_pos.mpr hn)
      (fun y hy hyx ↦ neg_ne_zero.mpr (hz (-y) (neg_ne_zero.mpr hy.ne')
        (by rw [abs_neg, abs_of_pos hy]; exact hyx.trans_lt hxr)))
      (right_barrier hrf h.reflect _ (neg_pos.mpr hn))
    exact mul_neg_of_neg_of_pos hn (by simpa [reflectField] using hneg)
  · rw [abs_of_pos hp] at hxr
    exact mul_neg_of_pos_of_neg hp (neg_of_barrier hf.continuous hp
      (fun y hy hyx ↦ hz _ hy.ne' (by rw [abs_of_pos hy]; exact hyx.trans_lt hxr))
      (right_barrier hf h x hp))

theorem LAS.reflect (h : LAS f) : LAS (reflectField f) := by
  obtain ⟨hls,r,hr,hb⟩ := h
  refine ⟨hls.reflect, r, hr, fun x hx ↦ ?_⟩
  simpa using mem_basin_reflect (hb (-x) (by simpa using hx))

theorem LAS.isolated (h : LAS f) (hf : LocallyLipschitz f) (h0 : f 0 = 0) :
    Isolated f := by
  obtain ⟨r,hr,hsgn⟩ := (las_iff hf h0).mp h
  refine ⟨r,hr,fun y hy hyr hz ↦ ?_⟩
  have hneg := hsgn y hy hyr
  simp [hz] at hneg

/-- With stability known, the only obstruction to attraction from the
right is another equilibrium between zero and the starting point. -/
theorem mem_basin_iff_no_zero_pos (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hls : LS f) (hx : 0 < x) :
    x ∈ Basin f ↔ ∀ y, 0 < y → y ≤ x → f y ≠ 0 := by
  rw [mem_basin_iff_pos hf h0 hx]
  refine ⟨fun h y hy hyx ↦ (h y hy hyx).ne, fun h y hy hyx ↦ ?_⟩
  exact neg_of_barrier hf.continuous hy (fun z hz hzy ↦ h z hz (hzy.trans hyx))
    (right_barrier hf hls _ hy)

/-- Distance to the nearest positive equilibrium, or +∞ when none exists. -/
noncomputable def rightRadius (f : ℝ → ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' {y : ℝ | 0 < y ∧ f y = 0})

/-- Distance to the nearest negative equilibrium, or +∞ when none exists. -/
noncomputable def leftRadius (f : ℝ → ℝ) : EReal := rightRadius (reflectField f)

theorem rightRadius_le (hy : 0 < x) (hz : f x = 0) : rightRadius f ≤ (x : EReal) :=
  sInf_le ⟨x, ⟨hy, hz⟩, rfl⟩

theorem le_rightRadius (h : ∀ y, 0 < y → f y = 0 → x ≤ y) : (x : EReal) ≤ rightRadius f := by
  apply le_sInf
  rintro _ ⟨y, ⟨hy, hz⟩, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h y hy hz)

theorem Isolated.rightRadius_pos (hi : Isolated f) : 0 < rightRadius f := by
  obtain ⟨r,hr,hz⟩ := hi
  apply lt_of_lt_of_le (b := (r : EReal)) (by exact_mod_cast hr)
  apply le_rightRadius
  intro y hy hyz
  by_contra! hyr
  exact hz y hy.ne' (by rwa [abs_of_pos hy]) hyz

theorem Isolated.reflect (hi : Isolated f) : Isolated (reflectField f) := by
  obtain ⟨r,hr,hz⟩ := hi
  exact ⟨r,hr, fun y hy hyr ↦ neg_ne_zero.mpr (hz (-y) (neg_ne_zero.mpr hy)
    (by simpa using hyr))⟩

theorem Isolated.leftRadius_pos (hi : Isolated f) : 0 < leftRadius f :=
  hi.reflect.rightRadius_pos

theorem mem_basin_iff_lt_rightRadius (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hls : LS f) (hx : 0 < x) :
    x ∈ Basin f ↔ (x : EReal) < rightRadius f := by
  rw [mem_basin_iff_no_zero_pos hf h0 hls hx]
  constructor
  · intro h
    have hnear := (hf.continuous.continuousAt (x := x)).eventually_ne (h x hx le_rfl)
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hnear
    apply lt_of_lt_of_le (b := ((x + ε : ℝ) : EReal)) (EReal.coe_lt_coe_iff.mpr (by linarith))
    apply le_rightRadius
    intro y hy hyz
    have hxy : x < y := lt_of_not_ge (fun hyx ↦ h y hy hyx hyz)
    by_contra! hyr
    have hm : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      linarith
    exact hb hm hyz
  · intro h y hy hyx hz
    exact h.not_ge ((rightRadius_le hy hz).trans (EReal.coe_le_coe_iff.mpr hyx))

/-- Lemma 2.1(iv). The strict inequalities against extended radii cover
finite and infinite endpoints, including the whole line. -/
theorem mem_basin_iff_radii (hf : LocallyLipschitz f) (h0 : f 0 = 0) (h : LAS f) :
    x ∈ Basin f ↔ ((-x : ℝ) : EReal) < leftRadius f ∧ (x : EReal) < rightRadius f := by
  have hi := h.isolated hf h0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hr := (show (x : EReal) < 0 by exact_mod_cast hx).trans hi.rightRadius_pos
    rw [and_iff_left hr, ← mem_basin_reflect_iff]
    exact mem_basin_iff_lt_rightRadius (locallyLipschitz_reflectField hf)
      (by simp [reflectField, h0]) h.1.reflect (neg_pos.mpr hx)
  · simp [zero_mem_basin hf h0, hi.leftRadius_pos, hi.rightRadius_pos]
  · have hl := (show ((-x : ℝ) : EReal) < 0 by exact_mod_cast neg_neg_of_pos hx).trans
      hi.leftRadius_pos
    rw [and_iff_right hl]
    exact mem_basin_iff_lt_rightRadius hf h0 h.1 hx

/-- Finite-endpoint version. The two radii are positive real numbers. -/
theorem basin_eq_Ioo_of_radii (hf : LocallyLipschitz f) (h0 : f 0 = 0) (h : LAS f)
    {l r : ℝ} (hl : leftRadius f = l) (hr : rightRadius f = r) :
    Basin f = Ioo (-l) r := by
  ext x
  rw [mem_basin_iff_radii hf h0 h, hl, hr, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff,
    neg_lt, mem_Ioo]

end Scalar
