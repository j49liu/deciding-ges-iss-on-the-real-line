import Rates.RateFamily
import Rates.CheckChains
import Rates.Forced

/-! Existence of exponential estimates, the two one-constant variants,
and verification at any fixed rational prefactor. -/

noncomputable section
namespace Rates
open Scalar.Numeric Scalar.Tail.Search

namespace Rate

theorem classify (P : Property) (K c : ℕ → QCode) (hK : Primrec K) (hc : Primrec c)
    (hk : ∀ i, 1 ≤ val (K i)) (hr : ∀ i, 0 < val (c i))
    (hcand : ∀ f, P f ↔ ∃ i, Estimate f (val (K i)) (val (c i)))
    (h₁ : ∀ f, PrefactorOne f ∧ RateOne f → P f)
    (h₂ : ∀ f, P f → GES f) : Complete Scalar.SigmaTwo Promises P := by
  constructor
  · obtain ⟨B,hB,hb⟩ := estimate_counter
    let R (z i : ℕ) := B (z,K i,c i)
    have hR : Scalar.Enumerable R :=
      pre hB (Primrec.fst.pair ((hK.comp .snd).pair (hc.comp .snd)))
    refine ⟨fun z => ∃ i, ¬R z i, ⟨R,hR,fun _ => Iff.rfl⟩,?_⟩
    intro a ha
    rw [hcand]
    exact exists_congr fun i => hb a ha.1.spec.1 ha.lip ha.2 _ _ (hk i) (hr i)
  · obtain ⟨D⟩ := family Universal.enumerable
    refine ⟨D.F,D.res,D.claims,?_⟩
    intro p hp
    obtain ⟨W,hW,hw⟩ := Scalar.finite_sections hp
    obtain ⟨u,hu,he⟩ := Universal.universal hW
    refine ⟨u,hu.to_comp,fun e => ?_⟩
    rw [hw e, show W e = Universal.U (u e) from funext fun n => propext (he e n)]
    refine ⟨fun h => h₁ _ (D.finite _ h),fun h => ?_⟩
    obtain ⟨k,d,hk,hd,hg⟩ := h₂ _ h
    obtain ⟨M,hM⟩ := exists_nat_ge (D.A*(1+k)*d⁻¹)
    refine (Set.finite_Iic M).subset ?_
    intro n hn
    exact Set.mem_Iic.mpr (by exact_mod_cast (D.bound _ n hn k d hk hd hg).trans hM)

def size (n : ℕ) := natQ (n+1)
def decay (n : ℕ) := invQ (size n)
theorem size_pr : Primrec size := natQ_pr.comp .succ
theorem decay_pr : Primrec decay := invQ_pr.comp size_pr
theorem size_ge (n : ℕ) : 1 ≤ val (size n) := by simp [size]
theorem decay_pos (n : ℕ) : 0 < val (decay n) := by
  rw [decay,inv_val]
  exact inv_pos.mpr (zero_lt_one.trans_le (size_ge n))

end Rate
open Rate

theorem ges_complete : Complete Scalar.SigmaTwo Promises GES :=
  classify GES size decay size_pr decay_pr size_ge decay_pos ges_candidates
    (fun _ h => h.1.ges) (fun _ h => h)

theorem prefactor_one_complete : Complete Scalar.SigmaTwo Promises PrefactorOne := by
  refine classify PrefactorOne (fun _ => natQ 1) decay (.const _) decay_pr (by simp)
    decay_pos ?_ (fun _ h => h.1) (fun _ h => h.ges)
  intro f
  simp only [nat_val,Nat.cast_one]
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨n,hn⟩ := exists_nat_ge c⁻¹
    refine ⟨n,he.weaken zero_le_one le_rfl ?_⟩
    simp only [decay,size,inv_val,nat_val,Nat.cast_add,Nat.cast_one]
    rw [inv_le_comm₀ (by positivity) hc]
    linarith
  · rintro ⟨n,he⟩
    exact ⟨_,decay_pos n,he⟩

theorem rate_one_complete : Complete Scalar.SigmaTwo Promises RateOne := by
  refine classify RateOne size (fun _ => natQ 1) size_pr (.const _) size_ge (by simp)
    ?_ (fun _ h => h.2) (fun _ h => h.ges)
  intro f
  simp only [nat_val,Nat.cast_one]
  constructor
  · rintro ⟨K,hK,he⟩
    obtain ⟨n,hn⟩ := exists_nat_ge K
    refine ⟨n,he.weaken (zero_le_one.trans hK) ?_ le_rfl⟩
    simp only [size,nat_val,Nat.cast_add,Nat.cast_one]
    linarith
  · rintro ⟨n,he⟩
    exact ⟨_,size_ge n,he⟩

namespace Rate

private def halted (e n : ℕ) :=
  Scalar.Machine.Predicate e.unpair.1 ∧ n = e.unpair.2

private theorem halted_re : Scalar.Enumerable halted := by
  have he : PrimrecPred fun z : ℕ × ℕ => z.2 = z.1.unpair.2 :=
    Primrec.eq.comp .snd (Primrec.snd.comp (Primrec.unpair.comp .fst))
  have h := pre Scalar.Machine.predicate_re
    (show Primrec fun z : ℕ × ℕ => z.1.unpair.1 from Primrec.fst.comp (Primrec.unpair.comp .fst))
  exact both h he.computablePred.to_re

private theorem halted_finite (e : ℕ) : Set.Finite {n | halted e n} :=
  (Set.finite_singleton e.unpair.2).subset fun _ h => h.2

theorem verify_hard {K : ℝ} (hK : 1 ≤ K) :
    FixedHard PiOne (fun f => Promises f ∧ RateOne f ∧ LinearGain f)
      (fun f => Estimate f K 1) := by
  obtain ⟨D⟩ := family halted_re
  obtain ⟨n,hn⟩ := exists_nat_gt (D.A*(1+K))
  refine ⟨D.F,D.res,?_,?_⟩
  · intro e
    obtain ⟨h₀,hpr⟩ := D.claims e
    obtain ⟨⟨c,hc,he⟩,hr⟩ := D.finite e (halted_finite e)
    refine ⟨h₀,hpr,hr,c⁻¹,inv_pos.mpr hc,
      (linear_gain_iff_estimate (D.res.locLip e) h₀ (inv_pos.mpr hc)).mpr ?_⟩
    simpa using he
  · intro p hp
    obtain ⟨u,hu,h⟩ := Scalar.bounded_matrix (p := fun e => ¬p e) hp
    refine ⟨fun e => Nat.pair (u e) n, (Primrec₂.natPair.comp hu (.const n)).to_comp,?_⟩
    intro e
    constructor
    · intro he
      apply Estimate.weaken _ zero_le_one hK le_rfl
      apply D.empty
      intro m hh
      apply ((h e).mpr _) he
      simpa using hh.1
    · intro he
      by_contra hp'
      have hu' : halted (Nat.pair (u e) n) n := by simp [halted,(h e).mp hp']
      have hb := D.bound _ _ hu' K 1 hK one_pos he
      exact hn.not_ge (by simpa using hb)

end Rate

theorem verify_complete (K : QCode) (hK : 1 ≤ val K) :
    Complete PiOne (fun f => Promises f ∧ (∃ K', 1 ≤ K' ∧ Estimate f K' 1) ∧ LinearGain f)
      (fun f => Estimate f (val K) 1) := by
  refine ⟨?_,verify_hard hK⟩
  obtain ⟨P,hP,h⟩ := estimate_counter
  have hp : REPred fun z => P (z,K,natQ 1) := pre hP (Primrec.id.pair (.const (K,natQ 1)))
  refine ⟨fun z => ¬P (z,K,natQ 1), hp.of_eq (fun _ => by simp),fun a ha => ?_⟩
  simpa using h a ha.1.spec.1 ha.lip ha.2 K (natQ 1) hK (by simp)


open Filter Real Set
open scoped Topology

/-- At slope −1 every exponential estimate with a finite prefactor has
rate at most one. This argument uses a comparison along one trajectory
and does not require differentiability of the flow in the initial state. -/
theorem Estimate.rate_le_one {f : ℝ → ℝ} {K c : ℝ} (he : Estimate f K c)
    (hf : LocallyLipschitz f) (h₀ : f 0 = 0) (hd : HasDerivAt f (-1) 0)
    (hK : 1 ≤ K) : c ≤ 1 := by
  by_contra! hc
  obtain ⟨d,hd₁,hdc⟩ := exists_between hc
  have hs := hd.tendsto_slope.eventually_const_lt (neg_lt_neg hd₁)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (show {x | x ≠ (0:ℝ) → -d < slope f 0 x} ∈ 𝓝 0 from
    eventually_nhdsWithin_iff.mp hs)
  let a := δ/2
  have ha : 0 < a := by unfold a; positivity
  have hi := he.inward hf h₀ (zero_lt_one.trans hc)
  obtain ⟨y,hy⟩ := he.1 a
  have hb (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f (y t) + d*y t := by
    obtain ⟨hl,hu⟩ := hy.confined hf h₀.ge (hi.neg ha).le (right_mem_Icc.mpr ha.le) ht
    rcases hl.eq_or_lt with hh|hh
    · rw [← hh,h₀]; simp
    have hh' : y t ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh]
      exact hu.trans_lt (by unfold a; linarith)
    have hg := h hh' hh.ne'
    rw [slope_def_field,h₀,sub_zero,sub_zero,lt_div_iff₀ hh] at hg
    linarith
  let v := fun t : ℝ => y t * exp (d*t)
  have hv : MonotoneOn v (Ici 0) := by
    have hdv (t : ℝ) (ht : 0 < t) : HasDerivAt v ((f (y t) + d*y t) * exp (d*t)) t := by
      have hh := (hy.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)
      convert hh.mul ((hasDerivAt_id' t).const_mul d).exp using 1
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hy.2.continuousOn.mul (by fun_prop : ContinuousOn (fun t => exp (d*t)) (Ici 0)))
    · rw [interior_Ici]
      exact fun t ht => (hdv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      change 0 ≤ deriv v t
      rw [(hdv t ht).deriv]
      exact mul_nonneg (hb t (le_of_lt ht)) (exp_pos _).le
  let t := (log K + 1)/(c-d)
  have ht : 0 ≤ t := div_nonneg (add_nonneg (log_nonneg hK) zero_le_one) (sub_nonneg.mpr hdc.le)
  have h₁ : a ≤ y t * exp (d*t) := by
    simpa [v,hy.1] using hv (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  have h₂ := (le_abs_self _).trans (he.2 a y hy t ht)
  rw [abs_of_pos ha] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  have h₄ : exp ((c-d)*t) ≤ K := by
    have hh : 1 ≤ K * exp (-((c-d)*t)) := by
      apply le_of_mul_le_mul_right _ ha
      rw [show -((c-d)*t) = -c*t+d*t by ring, exp_add]
      linarith
    rwa [exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _)] at hh
  have h₅ := log_le_log (exp_pos _) h₄
  rw [log_exp,show (c-d)*t = log K+1 from mul_div_cancel₀ _ (sub_ne_zero.mpr hdc.ne')] at h₅
  linarith

end Rates
