import Rates.Chains
import Rates.ForcedCompare

/-! A long crossing certificate prevents finite escape. Clipping the field
past the two certificates yields a trajectory on the desired time interval.
Uniqueness glues these intervals to give a global trajectory. -/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Set Relation Filter
open scoped Topology

def ForwardComplete (f : ℝ → ℝ) : Prop := ∀ x, ∃ γ, Scalar.Trajectory f x γ

namespace Forward
variable {f g y : ℝ → ℝ} {x T : ℝ} {p q : Node}

/-- At each height and time threshold there is a slow crossing farther out. -/
def Delays (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ p q : Node, (n:ℝ) < val p.1 ∧ (n:ℝ) < val q.2 - val p.2 ∧
    ReflTransGen (Edge (-f)) p q

theorem ordered (h : ReflTransGen (Edge f) p q) : val p.1 ≤ val q.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans he.1.le

private theorem crossing (hy : Trajectory g x y) (h : ReflTransGen (Edge (-f)) p q)
    (he : EqOn g f (Icc (val p.1) (val q.1)))
    (hx : x ≤ val p.1) (ht : 0 ≤ T) (hq : val q.1 ≤ y T) :
    val q.2 - val p.2 ≤ T := by
  induction h generalizing T with
  | refl => simpa
  | @tail r s h he' ih =>
    have hr := ordered h
    have hc : ContinuousOn y (Icc 0 T) := hy.2.continuousOn.mono Icc_subset_Ici_self
    have hb : IsCompact {t ∈ Icc 0 T | val s.1 ≤ y t} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hc)
        (fun _ h => h.1)
    obtain ⟨b,⟨⟨hb₀,hbT⟩,hb'⟩,hb₁⟩ := hb.exists_isLeast ⟨T,⟨ht,le_rfl⟩,hq⟩
    have ha : IsCompact {t ∈ Icc 0 b | y t ≤ val r.1} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le
        (hc.mono (Icc_subset_Icc_right hbT)) continuousOn_const) (fun _ h => h.1)
    obtain ⟨a,⟨⟨ha₀,hab⟩,ha'⟩,ha₁⟩ :=
      ha.exists_isGreatest ⟨0,⟨le_rfl,hb₀⟩,hy.1.le.trans (hx.trans hr)⟩
    have hab' : a < b := hab.lt_of_ne fun h =>
      (ha'.trans_lt (he'.1.trans_le hb')).ne (congrArg y h)
    obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope y (fun t => g (y t)) hab'
      (hc.mono (Icc_subset_Icc ha₀ hbT)) (fun t h => (hy.2 t (ha₀.trans h.1.le)).hasDerivAt
        (Ici_mem_nhds (ha₀.trans_lt h.1)))
    have hm : y c ∈ Icc (val r.1) (val s.1) := by
      constructor
      · exact le_of_not_gt fun h => hc'.1.not_ge (ha₁ ⟨⟨ha₀.trans hc'.1.le,hc'.2.le⟩,h.le⟩)
      · exact le_of_not_gt fun h => hc'.2.not_ge (hb₁
          ⟨⟨ha₀.trans hc'.1.le,hc'.2.le.trans hbT⟩,h.le⟩)
    rw [he (show y c ∈ Icc (val p.1) (val s.1) from ⟨hr.trans hm.1,hm.2⟩)] at hd
    have hdur := he'.2.2 _ hm
    rw [Pi.neg_apply,neg_neg,hd,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr hab')] at hdur
    have hba : val s.2 - val r.2 < b - a := by
      apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr he'.1.le)
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hb' ha')
        (sub_nonneg.mpr he'.2.1.le)).trans_lt (hdur.trans_eq (mul_comm _ _))
    have hya : val r.1 ≤ y a := by
      by_contra! hn
      obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hab (hc.mono (Icc_subset_Icc ha₀ hbT))
        (show val r.1 ∈ Icc (y a) (y b) from ⟨hn.le,he'.1.le.trans hb'⟩)
      have hua := ha₁ ⟨⟨ha₀.trans hu.1,hu.2⟩,hu'.le⟩
      exact hn.ne ((congrArg y (le_antisymm hu.1 hua)).trans hu')
    have hp := ih (he.mono (Icc_subset_Icc_right he'.1.le)) ha₀ hya
    linarith

private theorem clipped (hf : LocallyLipschitz f) {a b : ℝ} (hx : x ∈ Icc a b) :
    ∃ g y, EqOn g f (Icc a b) ∧ Trajectory g x y := by
  let u := fun z => |f (a-1)| * (a-z)
  let v := fun z => |f (b+1)| * (z-b)
  let g (z : ℝ) := f z + max 0 (u z) - max 0 (v z)
  have hu : LocallyLipschitz u := (show ContDiff ℝ 1 u by unfold u; fun_prop).locallyLipschitz
  have hv : LocallyLipschitz v := (show ContDiff ℝ 1 v by unfold v; fun_prop).locallyLipschitz
  have h₀ : LocallyLipschitz (fun _ : ℝ => (0:ℝ)) := (LipschitzWith.const 0).locallyLipschitz
  have hg : LocallyLipschitz g := (hf.add (h₀.max hu)).sub (h₀.max hv)
  have ha {z : ℝ} (h : a ≤ z) : max 0 (u z) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr h))
  have hb {z : ℝ} (h : z ≤ b) : max 0 (v z) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr h))
  obtain ⟨y,hy⟩ := exists_trajectory_of_trap hg (a := a-1) (b := b+1) (x := x)
    (by simp [g,hb (show a-1 ≤ b by linarith [hx.1,hx.2]),u]
        linarith [neg_le_abs (f (a-1))])
    (by simp [g,ha (show a ≤ b+1 by linarith [hx.1,hx.2]),v]
        linarith [le_abs_self (f (b+1))]) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨g,y,fun z hz => ?_,hy⟩
  simp [g,ha hz.1,hb hz.2]

private theorem segment (hf : LocallyLipschitz f) (h : Delays f) (h' : Delays (reflectField f))
    (x : ℝ) (_hT : 0 ≤ T) : ∃ y, Segment f (fun _ => 0) x y T := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max |x| T)
  obtain ⟨p,q,hp,hq,hc⟩ := h n
  obtain ⟨p',q',hp',hq',hc'⟩ := h' n
  have hr := ordered hc
  have hl := ordered hc'
  obtain ⟨hx,ht⟩ := max_le_iff.mp hn
  have hx₁ := (le_abs_self x).trans (hx.trans hp.le)
  have hx₂ := (neg_le_abs x).trans (hx.trans hp'.le)
  obtain ⟨g,y,he,hy⟩ := clipped hf (x := x) (a := -val q'.1) (b := val q.1)
    ⟨by linarith,hx₁.trans hr⟩
  have he₁ : EqOn g f (Icc (val p.1) (val q.1)) := he.mono (Icc_subset_Icc_left (by linarith))
  have he₂ : EqOn (reflectField g) (reflectField f) (Icc (val p'.1) (val q'.1)) := by
    intro z hz
    exact congrArg Neg.neg (he (show -z ∈ Icc (-val q'.1) (val q.1)
      from ⟨neg_le_neg hz.2,by linarith [hz.1]⟩))
  refine ⟨y,hy.1,hy.2.continuousOn.mono Icc_subset_Ici_self,fun t ht' => ?_⟩
  have hy₁ : y t ≤ val q.1 := le_of_not_gt fun hgt =>
    (ht'.2.trans_le ht).not_ge (hq.le.trans (crossing hy hc he₁ hx₁ ht'.1 hgt.le))
  have hy₂ : -val q'.1 ≤ y t := by
    by_contra! hh
    have ha := crossing hy.reflect hc' he₂ hx₂ ht'.1 (show val q'.1 ≤ -y t by linarith)
    linarith [ht'.2]
  simpa [drive,he (show y t ∈ Icc (-val q'.1) (val q.1) from ⟨hy₂,hy₁⟩)] using hy.2 t ht'.1

theorem complete (hf : LocallyLipschitz f) (h : Delays f) (h' : Delays (reflectField f)) :
    ForwardComplete f := by
  intro x
  choose z hz using fun a : ℝ => segment hf h h' x (abs_nonneg a)
  let y (t : ℝ) := z (|t|+1) t
  have heq (a : ℝ) : EqOn y (z a) (Icc 0 |a|) := by
    intro t ht
    let b := |t| + 1
    have htb : t ∈ Icc 0 |b| := ⟨ht.1, ((le_abs_self t).trans (lt_add_one _).le).trans
      (le_abs_self b)⟩
    rcases le_total |a| |b| with h|h
    · exact ((hz b).mono h).unique (hz a) hf ht
    · exact (hz b).unique ((hz a).mono h) hf htb
  refine ⟨y, (heq 0 (by simp)).trans (hz 0).1, fun t ht => ?_⟩
  let a := t+1
  have hta : t < |a| := (lt_add_one _).trans_le (le_abs_self a)
  have he := heq a (show t ∈ Icc 0 |a| from ⟨ht, hta.le⟩)
  rw [he]
  have hd : HasDerivWithinAt (z a) (f (z a t)) (Ici 0) t := by
    simpa [drive] using (hz a).2.2 t ⟨ht, hta⟩
  apply hd.congr_of_eventuallyEq _ he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hta)]
    with r hr hr' using heq a ⟨hr,le_of_lt hr'⟩

end Forward
end Rates
