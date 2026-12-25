import Scalar.AnalyticRational

/-! Rational Taylor polynomials with certified errors for the exponential and sine. -/

open Filter Set
open scoped Topology

namespace Scalar.Numeric
abbrev CCode := QCode × QCode

noncomputable def cval (a : CCode) : ℂ := ⟨val a.1, val a.2⟩

def sizeQ (a : CCode) : QCode := addQ (absQ a.1) (absQ a.2)

def addC (a b : CCode) : CCode := (addQ a.1 b.1, addQ a.2 b.2)

def mulC (a b : CCode) : CCode :=
  (subQ (mulQ a.1 b.1) (mulQ a.2 b.2), addQ (mulQ a.1 b.2) (mulQ a.2 b.1))

def nextTerm (z : CCode) (j : ℕ) (a : CCode) : CCode :=
  mulC (mulC a z) (invQ (natQ (j+1)), natQ 0)

def series (z : CCode) (n : ℕ) : CCode × CCode :=
  Nat.rec ((natQ 0, natQ 0), (natQ 1, natQ 0))
    (fun j x ↦ (addC x.1 x.2, nextTerm z j x.2)) n

@[simp] theorem cval_re (z : CCode) : (cval z).re = val z.1 := rfl
@[simp] theorem cval_im (z : CCode) : (cval z).im = val z.2 := rfl
@[simp] theorem cval_addC (a b : CCode) : cval (addC a b) = cval a + cval b := by
  apply Complex.ext <;> simp [addC]

@[simp] theorem cval_mulC (a b : CCode) : cval (mulC a b) = cval a * cval b := by
  apply Complex.ext <;> simp [mulC]

theorem cval_sizeQ (a : CCode) : ‖cval a‖ ≤ val (sizeQ a) := by
  simpa [sizeQ] using Complex.norm_le_abs_re_add_abs_im (cval a)

theorem cval_nextTerm (z : CCode) (j : ℕ) (a : CCode) :
    cval (nextTerm z j a) = cval a * cval z / ((j : ℂ) + 1) := by
  have hc : cval (invQ (natQ (j+1)),natQ 0) = ((j : ℂ) + 1)⁻¹ := by
    rw [show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by simp, ← Complex.ofReal_inv]
    apply Complex.ext <;> simp only [cval_re,cval_im,inv_val,nat_val,Complex.ofReal_re,Complex.ofReal_im,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  rw [nextTerm,cval_mulC,cval_mulC,hc,div_eq_mul_inv]

theorem series_spec (z : CCode) (n : ℕ) :
    cval (series z n).1 = ∑ j ∈ Finset.range n, cval z ^ j / (j.factorial : ℂ) ∧
    cval (series z n).2 = cval z ^ n / (n.factorial : ℂ) := by
  induction n with
  | zero =>
    change cval (natQ 0, natQ 0) = _ ∧ cval (natQ 1, natQ 0) = _
    constructor <;> apply Complex.ext <;> simp
  | succ n ih =>
    change cval (addC (series z n).1 (series z n).2) = _ ∧
      cval (nextTerm z n (series z n).2) = _
    rw [cval_addC, cval_nextTerm, ih.1, ih.2, Finset.sum_range_succ, Nat.factorial_succ,
      pow_succ]
    push_cast
    exact ⟨rfl,by simp [div_eq_mul_inv]; ring⟩

theorem sizeQ_pr : Primrec sizeQ :=
  addQ_pr.comp (absQ_pr.comp .fst) (absQ_pr.comp .snd)
theorem addC_pr : Primrec₂ addC :=
  ((addQ_pr.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (addQ_pr.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂

theorem mulC_pr : Primrec₂ mulC := by
  open Primrec in
    exact ((subQ_pr.comp
        (mulQ_pr.comp (fst.comp .fst) (fst.comp .snd))
        (mulQ_pr.comp (snd.comp .fst) (snd.comp .snd))).pair
      (addQ_pr.comp (mulQ_pr.comp (fst.comp .fst) (snd.comp .snd))
        (mulQ_pr.comp (snd.comp .fst) (fst.comp .snd)))).to₂

theorem series_pr : Primrec₂ series := by
  open Primrec in
    exact nat_rec (.const _) (g := fun z p ↦
      (addC p.2.1 p.2.2,nextTerm z p.1 p.2.2))
      (((addC_pr.comp (fst.comp (snd.comp .snd)) (snd.comp (snd.comp .snd))).pair
        (mulC_pr.comp (mulC_pr.comp (snd.comp (snd.comp .snd)) .fst)
          ((invQ_pr.comp (natQ_pr.comp (succ.comp (fst.comp .snd)))).pair (.const _)))).to₂)

def tailError (z : CCode) (n : ℕ) := mulQ (sizeQ (series z n).2) (natQ 2)

def expError (z : CCode) (rad : QCode) (n : ℕ) :=
  addQ (tailError z n)
    (mulQ (addQ (sizeQ (series z n).1) (tailError z n)) (mulQ (natQ 2) rad))

def admissible (z : CCode) (rad : QCode) (n : ℕ) : Prop :=
  ltQ (mulQ (natQ 2) (sizeQ z)) (natQ (n+1)) ∧ ltQ rad (natQ 1)

instance (z : CCode) (rad : QCode) (n : ℕ) : Decidable (admissible z rad n) := by
  unfold admissible
  infer_instance

theorem series_bound {z : CCode} {n : ℕ}
    (h : ltQ (mulQ (natQ 2) (sizeQ z)) (natQ (n+1))) :
    ‖Complex.exp (cval z) - cval (series z n).1‖ ≤ val (tailError z n) := by
  have ht : ‖cval z‖ / (n.succ : ℝ) ≤ 1/2 := by
    rw [ltQ_iff,mul_val,nat_val,nat_val] at h
    push_cast at h ⊢
    rw [div_le_iff₀ (by positivity)]
    linarith [cval_sizeQ z]
  rw [(series_spec z n).1, tailError, mul_val, nat_val]
  apply (Complex.exp_bound' ht).trans
  have hs := cval_sizeQ (series z n).2
  rw [(series_spec z n).2,norm_div,norm_pow,Complex.norm_natCast] at hs
  push_cast
  exact mul_le_mul_of_nonneg_right hs (by norm_num)

theorem expError_bound {z : CCode} {n : ℕ} {rad : QCode} (h : admissible z rad n)
    {w : ℂ} (hw : ‖w - cval z‖ ≤ val rad) :
    ‖Complex.exp w - cval (series z n).1‖ ≤ val (expError z rad n) := by
  have hrad := (ltQ_iff _ _).mp h.2
  rw [nat_val,Nat.cast_one] at hrad
  have htail := series_bound h.1
  have h1 : ‖Complex.exp (cval z)‖ ≤ val (sizeQ (series z n).1) + val (tailError z n) := by
    have hn := norm_le_norm_sub_add (Complex.exp (cval z)) (cval (series z n).1)
    linarith [cval_sizeQ (series z n).1]
  have h2 : ‖Complex.exp (w - cval z) - 1‖ ≤ 2 * val rad :=
    (Complex.norm_exp_sub_one_le (hw.trans hrad.le)).trans (by linarith)
  have hdiff := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [← norm_mul, mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one] at hdiff
  simp only [expError,add_val,mul_val,nat_val,Nat.cast_ofNat]
  rw [← dist_eq_norm] at hdiff htail ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add hdiff htail).trans_eq (add_comm _ _))

theorem tailError_pr : Primrec₂ tailError :=
  mulQ_pr.comp₂ (sizeQ_pr.comp₂ (Primrec.snd.comp₂ series_pr)) (Primrec.const _).to₂

theorem expError_pr : Primrec fun p : CCode × QCode × ℕ ↦ expError p.1 p.2.1 p.2.2 :=
  let htail := tailError_pr.comp (Primrec.fst (α := CCode) (β := QCode × ℕ))
    (Primrec.snd.comp .snd)
  addQ_pr.comp htail (mulQ_pr.comp
    (addQ_pr.comp (sizeQ_pr.comp (Primrec.fst.comp
      (series_pr.comp .fst (Primrec.snd.comp .snd)))) htail)
    (mulQ_pr.comp (.const _) (Primrec.fst.comp .snd)))

theorem admissible_pr : PrimrecPred fun p : CCode × QCode × ℕ ↦ admissible p.1 p.2.1 p.2.2 :=
  (ltQ_pr.comp (mulQ_pr.comp (.const _) (sizeQ_pr.comp .fst))
    (natQ_pr.comp (Primrec.succ.comp (Primrec.snd.comp .snd)))).and
      (ltQ_pr.comp (Primrec.fst.comp .snd) (.const _))

section Limits

variable {α : Type} {l : Filter α} {z : α → CCode} {w : ℂ} {N : α → ℕ}
    {r : α → QCode}

theorem tendsto_sizeQ (hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 w)) :
    Tendsto (fun i ↦ val (sizeQ (z i))) l (𝓝 (|w.re| + |w.im|)) := by
  simp only [sizeQ,add_val,abs_val]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hz).abs.add
    (Complex.continuous_im.continuousAt.tendsto.comp hz).abs

theorem admissible_eventually (hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 w))
    (hr : Tendsto (fun i ↦ val (r i)) l (𝓝 0)) (hn : Tendsto N l atTop) :
    ∀ᶠ i in l, admissible (z i) (r i) (N i) := by
  have h1 := (tendsto_sizeQ hz).eventually_lt_const (lt_add_one _)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  filter_upwards [h1,hr.eventually_lt_const zero_lt_one,
      h2.eventually (eventually_ge_atTop (2 * (|w.re| + |w.im| + 1)))] with i hi hri hni
  simp only [admissible,ltQ_iff,mul_val,nat_val,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact ⟨by change 2 * (|w.re| + |w.im| + 1) ≤ (N i : ℝ) at hni; linarith,hri⟩

theorem tail_tendsto (hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 w)) (hn : Tendsto N l atTop) :
    Tendsto (fun i ↦ val (tailError (z i) (N i))) l (𝓝 0) := by
  have hterm : Tendsto (fun i ↦ cval (series (z i) (N i)).2) l (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (‖w‖ + 1)).comp hn)
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hz.norm.eventually_lt_const (lt_add_one _)] with i hi
    rw [(series_spec _ _).2,norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi.le _) (by positivity)
  have hs := (tendsto_sizeQ hterm).mul
    (tendsto_const_nhds (x := (2 : ℝ)))
  simpa [tailError] using hs

theorem series_tendsto (hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 w)) (hn : Tendsto N l atTop) :
    Tendsto (fun i ↦ cval (series (z i) (N i)).1) l (𝓝 (Complex.exp w)) := by
  have hdiff : Tendsto (fun i ↦ Complex.exp (cval (z i)) - cval (series (z i) (N i)).1)
      l (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    have hr : Tendsto (fun _ : α ↦ val (natQ 0)) l (𝓝 0) := by
      simp only [nat_val,Nat.cast_zero]
      exact tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tail_tendsto hz hn) (.of_forall fun _ ↦ norm_nonneg _) ?_
    exact (admissible_eventually hz hr hn).mono (fun _ h ↦ series_bound h.1)
  have he : Tendsto (fun i ↦ Complex.exp (cval (z i))) l (𝓝 (Complex.exp w)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hz
  simpa only [sub_zero, sub_sub_cancel] using he.sub hdiff

theorem expError_tendsto (hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 w))
    (hr : Tendsto (fun i ↦ val (r i)) l (𝓝 0)) (hn : Tendsto N l atTop) :
    Tendsto (fun i ↦ val (expError (z i) (r i) (N i))) l (𝓝 0) := by
  have ht := tail_tendsto hz hn
  have hs := tendsto_sizeQ (series_tendsto hz hn)
  simpa [expError] using ht.add ((hs.add ht).mul (hr.const_mul 2))

end Limits
end Scalar.Numeric
