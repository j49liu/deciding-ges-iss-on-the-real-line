import Rates.Degree
import Rates.ClassifyGrowth

/-! # Existence of a computable gain in both expression classes -/

namespace Rates
open Scalar Scalar.Machine

theorem computable_gain_complete {K : ℝ} (hK : 1 < K) :
    Complete SigmaThree (fun f => Nominal K f ∧ ISS f) ComputableGain := by
  obtain ⟨p,hp,hu⟩ := upper_gain
  obtain ⟨g,hg,hi,hr⟩ := degree hK Universal.enumerable
  exact ⟨⟨p,hp,fun a ha => (hu _ ha.1.spec.1 ha.lip.continuous).trans
      (computable_gain_iff ha.1.spec.1 ha.lip ha.2).symm⟩,
    g,hg.restricted,fun e => ⟨hg.zero e,hg.nominal e,hi e⟩,hr.reduction⟩

theorem growth_degree {A : ℕ → ℕ → Prop} {K : ℝ} (hK : 1 < K) (hA : Scalar.Enumerable A) :
    ∃ g, GrowthFamily g K ∧ (∀ e, ISS (g e)) ∧ Realizes A g := by
  obtain ⟨U,hu,hmem,huniq⟩ := first_entry hA
  have h : Entries A U := ⟨hu,hmem,huniq⟩
  obtain ⟨Q,N,hq⟩ := encode_relation (U := U) hu.computablePred.to_re
  obtain ⟨g,hg,hh⟩ := hq.growth_column hK
  obtain ⟨a,ha,he⟩ := hg.exponential.codes
  exact ⟨g,hg,h.realizes hh hg.exponential.locLip hg.zero hg.inward ha
    (fun e => ⟨(he e).1.spec.1,(he e).2⟩)⟩

theorem growth_computable_gain_complete {K : ℝ} (hK : 1 < K) :
    ExpComplete SigmaThree (fun f => Nominal K f ∧ Growth f ∧ ISS f) ComputableGain := by
  obtain ⟨p,hp,hu⟩ := upper_gain
  obtain ⟨g,hg,hi,hr⟩ := growth_degree hK Universal.enumerable
  exact ⟨⟨p,hp,fun a ha => (hu _ ha.1.spec.1 ha.lip.continuous).trans
      (computable_gain_iff ha.1.spec.1 ha.lip ha.2).symm⟩,
    g,hg.exponential,fun e => ⟨hg.zero e,hg.nominal e,hg.growth e,hi e⟩,hr.reduction⟩

theorem no_majorant {K : ℝ} (hK : 1 < K) :
    ∃ a : Expr, Domain a ∧ Nominal K a.eval ∧ ISS a.eval ∧
      ∀ γ, Gain a.eval γ → ∀ b : ℕ → ℕ, Computable b →
        ¬ ∀ j : ℕ, 0 < j → γ j ≤ (b j : ℝ) := by
  let U := fun (_ : ℕ) => First
  have hu : REPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2 :=
    (PrimrecPred.computablePred
      (first_primrec.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))).to_re
  obtain ⟨Q,N,hq⟩ := encode_relation hu
  obtain ⟨g,hg,hh⟩ := hq.column_family hK
  obtain ⟨a,_,he⟩ := hg.restricted.codes
  refine ⟨a 0,⟨(he _).1,by rw [(he _).2,hg.zero]⟩,?_⟩
  rw [(he _).2]
  refine ⟨hg.nominal 0,(iss_iff (hg.restricted.locLip _) (hg.zero _)).mpr
    ⟨hg.inward _,(hh.proper _).mpr first_finite⟩,?_⟩
  obtain ⟨C,hC,hit⟩ := hh.hit
  intro γ hγ b hb h
  have hc : Primrec fun j : ℕ => C*(1+j) :=
    Primrec.nat_mul.comp (.const C) (Primrec.nat_add.comp (.const 1) .id)
  apply no_first_bound _ (hb.comp hc.to_comp)
  intro j n hn
  obtain ⟨s,hns,hf⟩ := hit 0 j n hn
  have hh' : |g 0 s| ≤ ((C*(1+j) : ℕ):ℝ) := by push_cast; exact hf
  have hm := hγ.kinf.2.2.1.monotoneOn
    (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hh'
  exact_mod_cast ((hns.trans (le_abs_self s)).trans (hγ.hold s)).trans
    (hm.trans (h _ (Nat.mul_pos hC (by omega))))

end Rates
