import Scalar.RecurrenceSearch
import Rates.ForwardTime
import Rates.Slow
import Rates.Encoding
import Rates.Hierarchy

/-! Reversing the slow family. Infinite sections give arbitrarily long
crossings. Finite sections give tail speed at least x². -/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Set intervalIntegral MeasureTheory

namespace Forward

private theorem tail_escape {f : ℝ → ℝ} (hf : LocallyLipschitz f) (hi : Inward f)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ x, R ≤ x → x^2 ≤ -f x) : ¬ForwardComplete (-f) := by
  intro hfc
  obtain ⟨n,hn⟩ := exists_nat_ge R
  obtain ⟨p,q,hp,ht,hc⟩ := delays hf.neg hfc n
  rw [neg_neg] at hc
  have hp' := (hR.trans hn).trans hp.le
  have ha := zero_lt_one.trans_le hp'
  obtain ⟨hab,hT⟩ := chain_time hf.continuous hi ha hc
  have hb := ha.trans_le hab
  have hx (x : ℝ) (h : x ∈ uIcc (val p.1) (val q.1)) : 0 < x :=
    lt_of_lt_of_le (lt_min ha hb) h.1
  have hg : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc (val p.1) (val q.1)) :=
    (continuousOn_id.pow 2).inv₀ fun x h => (sq_pos_of_pos (hx x h)).ne'
  have hd (x : ℝ) (h : x ∈ uIcc (val p.1) (val q.1)) :
      HasDerivAt (fun x => -x⁻¹) ((x^2)⁻¹) x := by
    simpa [neg_div,one_div] using! ((hasDerivAt_id' x).inv (hx x h).ne').neg
  have hh := integral_mono_on hab (inv_int hf.continuous hi ha hb) hg.intervalIntegrable
    (fun x hx => by
      simpa only [one_div] using one_div_le_one_div_of_le
        (sq_pos_of_pos (ha.trans_le hx.1)) (h x ((hn.trans hp.le).trans hx.1)))
  rw [integral_eq_sub_of_hasDerivAt hd hg.intervalIntegrable] at hh
  unfold Time at hT
  linarith [inv_le_one_of_one_le₀ hp',inv_pos.mpr hb]

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}

private theorem finite (h : Rates.Encodes U Q N) {e m : ℕ} (hm : 1 ≤ m)
    (hs : Set.Finite {z : ℕ × ℕ | U e z.1 z.2}) :
    ¬ForwardComplete (-(Slow.field Q m e)) := by
  obtain ⟨R,hR,hb⟩ := Slow.finite_tail h hs
  apply tail_escape ((Slow.field_res h.q m).locLip e) (Slow.inward Q m e) hR
  intro x hx
  have hx' := hR.trans hx
  have hq := hb x (hx.trans (le_abs_self _))
  have hh : x ≤ Slow.base Q e x := by
    unfold Slow.base
    have hpow := one_le_pow₀ hq (n := 4)
    nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg x),sq_nonneg (1-(x*Q e x)^2)]
  have hg : x ≤ Slow.base Q e x^m :=
    hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ (hx'.trans hh) hm)
  simpa only [Slow.field,neg_mul,neg_neg,← sq] using
    (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hx'))

theorem reverse {W : ℕ → ℕ → Prop}
    (h : Rates.Encodes (fun e j n => j = 0 ∧ W e n) Q N) :
    ∃ m : ℕ, ∀ e, Set.Infinite {l | W e l} ↔ ForwardComplete (-(Slow.field Q m e)) := by
  obtain ⟨m,A,hm,hA,hs⟩ := Slow.slow_time h
  refine ⟨m,fun e => ⟨fun hInf => ?_,fun hfc hf => finite h hm ?_ hfc⟩⟩
  · let f := Slow.field Q m e
    have hf : LocallyLipschitz f := (Slow.field_res h.q m).locLip e
    have he : reflectField (-f) = -f := by
      funext x
      simp [reflectField,f,Slow.odd h m e x]
    rw [iff_delays hf.neg,he,and_self]
    intro n
    obtain ⟨k,hk⟩ := exists_nat_gt (max (n:ℝ) (A*n))
    obtain ⟨l,hu,hl⟩ := hInf.exists_gt k
    have hnl := (max_lt_iff.mp hk).1.trans (show (k:ℝ) < l by exact_mod_cast hl)
    have hal := (max_lt_iff.mp hk).2.trans (show (k:ℝ) < l by exact_mod_cast hl)
    obtain ⟨a,b,ha,hla,hab,_,hT⟩ := hs e 0 l ⟨rfl,hu⟩
    have hn := lt_of_mul_lt_mul_left (hal.trans_le hT) hA.le
    exact delay_of_time hf.neg.continuous n (hnl.trans_le hla) hab
      (fun x hx => neg_pos.mpr ((Slow.inward Q m e).neg ((zero_lt_one.trans_le ha).trans_le hx.1))) hn
  · exact ((Set.finite_singleton 0).prod hf).subset (fun _ h => h)

end Forward
open Scalar.Tail.Search

theorem Forward.family {W : ℕ → ℕ → Prop} (hW : Scalar.Enumerable W) :
    ∃ g, Restricted g ∧ ∀ e, g e 0 = 0 ∧ Function.Odd (g e) ∧ HasDerivAt (g e) 1 0 ∧
      (∀ x, x ≠ 0 → 0 < x * g e x) ∧ (Set.Infinite {n | W e n} ↔ ForwardComplete (g e)) := by
  have hi : PrimrecPred (fun z : ℕ × ℕ × ℕ => z.2.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)
  have hu : REPred (fun z : ℕ × ℕ × ℕ => z.2.1 = 0 ∧ W z.1 z.2.2) :=
    both hi.computablePred.to_re (pre (show REPred (fun z : ℕ × ℕ => W z.1 z.2) from hW)
      (Primrec.fst.pair (Primrec.snd.comp .snd)))
  obtain ⟨Q,N,h⟩ := Rates.encode_relation (U := fun e j n => j=0 ∧ W e n) hu
  obtain ⟨m,hm⟩ := Forward.reverse h
  refine ⟨_,(Slow.field_res h.q m).neg,fun e => ?_⟩
  refine ⟨by simp [Slow.field],?_,?_,?_,?_⟩
  · intro x
    exact congrArg Neg.neg (Slow.odd h m e x)
  · simpa using! (Slow.slope h.q m e).neg
  · intro x hx
    rw [mul_neg]
    exact neg_pos.mpr (Slow.inward _ _ _ _ hx)
  · exact hm e

theorem lower_forward (p : ℕ → Prop) (hp : Scalar.PiTwo p) :
    ∃ g, Rates.Restricted g ∧ ∀ e, g e 0 = 0 ∧ Function.Odd (g e) ∧ HasDerivAt (g e) 1 0 ∧
      (∀ x, x ≠ 0 → 0 < x * g e x) ∧ (p e ↔ ForwardComplete (g e)) := by
  obtain ⟨W,hW,hw⟩ := finite_sections hp
  obtain ⟨g,hg,h⟩ := Forward.family hW
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨h₀,ho,hd,hs,he⟩ := h e
  exact ⟨h₀,ho,hd,hs,(show p e ↔ Set.Infinite {n | W e n} by
      simpa only [not_not,Set.Infinite] using not_congr (hw e)).trans he⟩

end Rates
