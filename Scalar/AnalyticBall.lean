import Scalar.AnalyticTaylor

/-!
# Rational balls with a validity bit

Each operation has an enclosure theorem and a continuity theorem.
The bit is false when an intermediate denominator cannot be certified
nonzero or the Taylor estimate has yet to apply.
-/
open Filter Set
open scoped Topology

namespace Scalar.Numeric
abbrev Box := QCode × QCode × Bool

namespace Box
def pt (q : QCode) : Box := (q,natQ 0,true)

def add (a b : Box) : Box :=
  (addQ a.1 b.1,addQ a.2.1 b.2.1,a.2.2 && b.2.2)

def neg (a : Box) : Box := (negQ a.1,a.2.1,a.2.2)

def mul (a b : Box) : Box :=
  (mulQ a.1 b.1,
    addQ (mulQ (absQ a.1) b.2.1) (mulQ a.2.1 (addQ (absQ b.1) b.2.1)),
    a.2.2 && b.2.2)

def inv (a : Box) : Box :=
  (invQ a.1,mulQ a.2.1 (invQ (mulQ (absQ a.1) (subQ (absQ a.1) a.2.1))),
    a.2.2 && decide (ltQ a.2.1 (absQ a.1)))

def exp (a : Box) (n : ℕ) : Box :=
  let z := (a.1,natQ 0)
  ((series z n).1.1,expError z a.2.1 n,a.2.2 && decide (admissible z a.2.1 n))

def sin (a : Box) (n : ℕ) : Box :=
  let z := (natQ 0,a.1)
  ((series z n).1.2,expError z a.2.1 n,a.2.2 && decide (admissible z a.2.1 n))

def Contains (a : Box) (x : ℝ) : Prop := |x - val a.1| ≤ val a.2.1
def Valid (a : Box) : Prop := a.2.2 = true

variable {a b : Box} {x y : ℝ}

theorem pt_contains (q : QCode) : Contains (pt q) (val q) := by simp [Contains,pt]

theorem Contains.nonneg (ha : Contains a x) : 0 ≤ val a.2.1 :=
  (abs_nonneg _).trans ha

theorem Contains.bound (ha : Contains a x) : |x| ≤ |val a.1| + val a.2.1 := by
  have hm := abs_add_le (x - val a.1) (val a.1)
  rw [sub_add_cancel] at hm
  exact hm.trans ((add_le_add ha le_rfl).trans_eq (add_comm _ _))

theorem Contains.add (ha : Contains a x) (hb : Contains b y) :
    Contains (add a b) (x+y) := by
  simp only [Contains,Box.add,add_val]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Contains.neg (ha : Contains a x) : Contains (neg a) (-x) := by
  simp only [Contains,Box.neg,neg_val,neg_sub_neg, abs_sub_comm (val a.1) x]
  exact ha

theorem Contains.mul (ha : Contains a x) (hb : Contains b y) :
    Contains (mul a b) (x*y) := by
  simp only [Contains,Box.mul,mul_val,add_val,abs_val]
  rw [show x*y - val a.1 * val b.1 =
      val a.1 * (y - val b.1) + (x - val a.1)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_mul ha hb.bound (abs_nonneg _) ha.nonneg)

theorem Contains.inv (ha : Contains a x) (hv : Valid (inv a)) :
    x ≠ 0 ∧ Contains (inv a) x⁻¹ := by
  have h : val a.2.1 < |val a.1| := by
    simpa [ltQ_iff] using (show a.2.2 = true ∧ ltQ a.2.1 (absQ a.1) by
      simpa [Valid,Box.inv] using hv).2
  have hpos := ha.nonneg.trans_lt h
  have h1 := abs_sub_abs_le_abs_sub (val a.1) x
  rw [abs_sub_comm (val a.1) x] at h1
  have h2 : |val a.1| - val a.2.1 ≤ |x| := by unfold Contains at ha; linarith
  have hx := (sub_pos.mpr h).trans_le h2
  have hne := abs_pos.mp hx
  refine ⟨hne,?_⟩
  simp only [Contains,Box.inv,inv_val,mul_val,abs_val,sub_val,← div_eq_mul_inv]
  rw [inv_sub_inv hne (abs_pos.mp hpos),abs_div,abs_mul,abs_sub_comm]
  exact div_le_div₀ ha.nonneg ha (mul_pos hpos (sub_pos.mpr h))
    ((mul_le_mul_of_nonneg_left h2 hpos.le).trans_eq (mul_comm _ _))

@[simp] theorem real_embed (q : QCode) : cval (q,natQ 0) = (val q : ℂ) := by
  apply Complex.ext <;> simp

@[simp] theorem imag_embed (q : QCode) : cval (natQ 0,q) = (val q : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

@[simp] theorem real_exp (x : ℝ) : (Complex.exp (x : ℂ)).re = Real.exp x := by
  rw [← Complex.ofReal_exp,Complex.ofReal_re]

@[simp] theorem imag_exp (x : ℝ) : (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem Contains.exp (ha : Contains a x) {n : ℕ} (hv : Valid (exp a n)) :
    Contains (exp a n) (Real.exp x) := by
  simp only [Valid,Box.exp,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hw : ‖(x : ℂ) - cval (a.1,natQ 0)‖ ≤ val a.2.1 := by
    simpa [Contains,← Complex.ofReal_sub] using ha
  have h := expError_bound hv.2 hw
  simpa [Contains,Box.exp] using (Complex.abs_re_le_norm _).trans h

theorem Contains.sin (ha : Contains a x) {n : ℕ} (hv : Valid (sin a n)) :
    Contains (sin a n) (Real.sin x) := by
  simp only [Valid,Box.sin,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hw : ‖(x : ℂ) * Complex.I - cval (natQ 0,a.1)‖ ≤ val a.2.1 := by
    simpa [Contains,← sub_mul,← Complex.ofReal_sub] using ha
  have h := expError_bound hv.2 hw
  simpa [Contains,Box.sin] using (Complex.abs_im_le_norm _).trans h

/-- The centers converge and the radii tend to zero. The validity bit
must be true eventually. -/
structure Converges {α : Type} (a : α → Box) (l : Filter α) (x : ℝ) : Prop where
  center : Tendsto (fun i ↦ val (a i).1) l (𝓝 x)
  radius : Tendsto (fun i ↦ val (a i).2.1) l (𝓝 0)
  good : ∀ᶠ i in l, Valid (a i)

section
variable {α : Type} {l : Filter α} {A B : α → Box} {N : α → ℕ}

theorem const_converges (q : QCode) : Converges (fun _ ↦ pt q) l (val q) :=
  ⟨tendsto_const_nhds, by simp only [pt,nat_val,Nat.cast_zero]; exact tendsto_const_nhds,
    .of_forall (fun _ ↦ rfl)⟩

theorem Converges.add (hA : Converges A l x) (hB : Converges B l y) :
    Converges (fun i ↦ add (A i) (B i)) l (x+y) := by
  constructor
  · simpa [Box.add] using hA.center.add hB.center
  · simpa [Box.add] using hA.radius.add hB.radius
  · simpa [Valid, Box.add] using hA.good.and hB.good

theorem Converges.neg (hA : Converges A l x) :
    Converges (fun i ↦ neg (A i)) l (-x) :=
  ⟨by simpa [Box.neg] using hA.center.neg, hA.radius,hA.good⟩

theorem Converges.mul (hA : Converges A l x) (hB : Converges B l y) :
    Converges (fun i ↦ mul (A i) (B i)) l (x*y) := by
  constructor
  · simpa [Box.mul] using hA.center.mul hB.center
  · simpa [Box.mul] using (hA.center.abs.mul hB.radius).add
      (hA.radius.mul (hB.center.abs.add hB.radius))
  · simpa [Valid, Box.mul] using hA.good.and hB.good

theorem Converges.inv (hA : Converges A l x) (hx : x ≠ 0) :
    Converges (fun i ↦ inv (A i)) l x⁻¹ := by
  constructor
  · simpa [Box.inv] using hA.center.inv₀ hx
  · have hn : |x| * (|x| - 0) ≠ 0 := by simp [hx]
    simpa [Box.inv] using hA.radius.mul
      ((hA.center.abs.mul (hA.center.abs.sub hA.radius)).inv₀ hn)
  · have hp := abs_pos.mpr hx
    filter_upwards [hA.good, hA.radius.eventually_lt_const (half_pos hp),
      hA.center.abs.eventually_const_lt (half_lt_self hp)] with i hg hr hc
    simpa [Valid,Box.inv,ltQ_iff] using And.intro hg (hr.trans hc)

theorem Converges.exp (hA : Converges A l x) (hn : Tendsto N l atTop) :
    Converges (fun i ↦ exp (A i) (N i)) l (Real.exp x) := by
  let z := fun i ↦ ((A i).1,natQ 0)
  have hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 (x : ℂ)) := by
    simp only [z, real_embed]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hA.center
  constructor
  · have h := Complex.continuous_re.continuousAt.tendsto.comp (series_tendsto hz hn)
    simpa only [Function.comp_def, cval_re,real_exp,Box.exp,z] using h
  · exact expError_tendsto hz hA.radius hn
  · simpa only [Valid,Box.exp,Bool.and_eq_true,decide_eq_true_eq,z]
      using hA.good.and (admissible_eventually hz hA.radius hn)

theorem Converges.sin (hA : Converges A l x) (hn : Tendsto N l atTop) :
    Converges (fun i ↦ sin (A i) (N i)) l (Real.sin x) := by
  let z := fun i ↦ (natQ 0,(A i).1)
  have hz : Tendsto (fun i ↦ cval (z i)) l (𝓝 ((x : ℂ) * Complex.I)) := by
    simp only [z, imag_embed]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hA.center).mul_const _
  constructor
  · have h := Complex.continuous_im.continuousAt.tendsto.comp (series_tendsto hz hn)
    simpa only [Function.comp_def,cval_im,imag_exp,Box.sin,z] using h
  · exact expError_tendsto hz hA.radius hn
  · simpa only [Valid,Box.sin,Bool.and_eq_true,decide_eq_true_eq,z]
      using hA.good.and (admissible_eventually hz hA.radius hn)
end

theorem pt_pr : Primrec pt := Primrec.id.pair (.const _)

theorem neg_pr : Primrec neg :=
  (negQ_pr.comp Primrec.fst).pair .snd

theorem add_pr : Primrec₂ add := by
  open Primrec in
    exact ((addQ_pr.comp (fst.comp .fst) (fst.comp .snd)).pair
      ((addQ_pr.comp (fst.comp (snd.comp .fst)) (fst.comp (snd.comp .snd))).pair
        (Primrec.and.comp (snd.comp (snd.comp .fst)) (snd.comp (snd.comp .snd))))).to₂

theorem mul_pr : Primrec₂ mul := by
  open Primrec in
    exact ((mulQ_pr.comp (fst.comp .fst) (fst.comp .snd)).pair
      ((addQ_pr.comp
        (mulQ_pr.comp (absQ_pr.comp (fst.comp .fst)) (fst.comp (snd.comp .snd)))
        (mulQ_pr.comp (fst.comp (snd.comp .fst))
          (addQ_pr.comp (absQ_pr.comp (fst.comp .snd)) (fst.comp (snd.comp .snd))))).pair
        (Primrec.and.comp (snd.comp (snd.comp .fst)) (snd.comp (snd.comp .snd))))).to₂

theorem inv_pr : Primrec inv := by
  have ha : Primrec (fun a : Box ↦ absQ a.1) := absQ_pr.comp .fst
  have hr : Primrec (fun a : Box ↦ a.2.1) := Primrec.fst.comp .snd
  exact (invQ_pr.comp Primrec.fst).pair
    ((mulQ_pr.comp hr (invQ_pr.comp (mulQ_pr.comp ha (subQ_pr.comp ha hr)))).pair
      (Primrec.and.comp (Primrec.snd.comp .snd) (ltQ_pr.comp hr ha).decide))

theorem exp_pr : Primrec₂ exp := by
  have hz : Primrec (fun p : Box × ℕ ↦ (p.1.1,natQ 0)) :=
    (Primrec.fst.comp .fst).pair (.const _)
  have hr : Primrec (fun p : Box × ℕ ↦ ((p.1.1,natQ 0),p.1.2.1,p.2)) :=
    hz.pair ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)
  exact ((Primrec.fst.comp (Primrec.fst.comp (series_pr.comp hz .snd))).pair
    ((expError_pr.comp hr).pair (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
      (admissible_pr.comp hr).decide))).to₂

theorem sin_pr : Primrec₂ sin := by
  have hz : Primrec (fun p : Box × ℕ ↦ (natQ 0,p.1.1)) :=
    (Primrec.const _).pair (Primrec.fst.comp .fst)
  have hr : Primrec (fun p : Box × ℕ ↦ ((natQ 0,p.1.1),p.1.2.1,p.2)) :=
    hz.pair ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)
  exact ((Primrec.snd.comp (Primrec.fst.comp (series_pr.comp hz .snd))).pair
    ((expError_pr.comp hr).pair (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
      (admissible_pr.comp hr).decide))).to₂

end Box
end Scalar.Numeric
