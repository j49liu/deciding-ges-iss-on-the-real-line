import Rates.FastForcing
import Rates.FastGain
import Rates.Universal
import Rates.Upper
import Rates.Forced
import Rates.Encoding

/-! # Classifying ISS and the existence of a linear gain

We fix one enumerable relation before choosing the source predicate.
The two reductions differ only in how they use the labels of its roots.
-/

noncomputable section
namespace Rates
open Scalar Real Set

namespace Universal

def W (e j n : ℕ) := U e (Nat.pair j n)

private theorem re_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Primrec f) :
    REPred (fun x => p (f x)) := Partrec.comp hp hf.to_comp

private theorem pair_enum {R : ℕ → ℕ → Prop} (hr : Enumerable R) :
    REPred (fun z : ℕ × ℕ × ℕ => R z.1 (Nat.pair z.2.1 z.2.2)) := by
  have hp : Primrec (fun z : ℕ × ℕ × ℕ => (z.1, Nat.pair z.2.1 z.2.2)) :=
    .pair .fst (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  exact re_comp (p := fun z : ℕ × ℕ => R z.1 z.2) hr hp

theorem w_enumerable : REPred (fun z : ℕ × ℕ × ℕ => W z.1 z.2.1 z.2.2) :=
  pair_enum enumerable

theorem reduce_triples {R : ℕ → ℕ → ℕ → Prop}
    (hr : REPred (fun z : ℕ × ℕ × ℕ => R z.1 z.2.1 z.2.2)) :
    ∃ u : ℕ → ℕ, Primrec u ∧ ∀ e j n, R e j n ↔ W (u e) j n := by
  have h : Enumerable (fun e i => R e i.unpair.1 i.unpair.2) :=
    Partrec.comp hr (Primrec.fst.pair (Primrec.unpair.comp .snd)).to_comp
  obtain ⟨u, hu, hh⟩ := universal h
  exact ⟨u, hu, fun e j n => by simpa [W] using hh e (Nat.pair j n)⟩

theorem reduce_columns {p : ℕ → Prop} (hp : PiThree p) :
    ∃ u : ℕ → ℕ, Primrec u ∧ ∀ e, p e ↔ ∀ j, Set.Finite {n | W (u e) j n} := by
  obtain ⟨R, hr, h⟩ := finite_columns hp
  obtain ⟨u, hu, hh⟩ := reduce_triples hr
  exact ⟨u, hu, fun e => by simp only [h e, hh]⟩

/-- To test finiteness of a section, place all its entries in column zero. -/
theorem reduce_pairs {p : ℕ → Prop} (hp : SigmaTwo p) :
    ∃ u : ℕ → ℕ, Primrec u ∧ ∀ e,
      p e ↔ Set.Finite {q : ℕ × ℕ | W (u e) q.1 q.2} := by
  obtain ⟨R, hr, h⟩ := finite_sections hp
  obtain ⟨b,hb,hb'⟩ := bounded_matrix (p := fun z : ℕ × ℕ => R z.1 z.2) hr
  let S (e j n : ℕ) := j = 0 ∧ R e n
  have hs : REPred (fun z : ℕ × ℕ × ℕ => S z.1 z.2.1 z.2.2) := by
    let P (z : ℕ × ℕ × ℕ) (k : ℕ) :=
      z.2.1 = 0 ∧ Machine.BoundedTrace (b (z.1,z.2.2)) k
    have hz : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => z.1.2) := Primrec.snd.comp .fst
    have hP : PrimrecPred (fun z : (ℕ × ℕ × ℕ) × ℕ => P z.1 z.2) :=
      (Primrec.eq.comp (Primrec.fst.comp hz) (.const 0)).and
        (Machine.boundedTrace_primrecRel.comp
          (hb.comp ((Primrec.fst.comp .fst).pair (Primrec.snd.comp hz))) .snd)
    have he : (fun z : ℕ × ℕ × ℕ => S z.1 z.2.1 z.2.2) = fun z => ∃ k, P z k := by
      funext z
      exact propext (by simp only [S,P, ← exists_and_left, hb' (z.1,z.2.2),
        Machine.predicate_iff_exists_bound])
    rw [he]
    exact exists_re hP.computablePred
  obtain ⟨u,hu,hh⟩ := reduce_triples hs
  refine ⟨u,hu,fun e => ?_⟩
  rw [h e]
  simp only [← hh, S]
  constructor
  · intro hf
    refine (hf.image (Prod.mk 0)).subset ?_
    rintro ⟨j,n⟩ ⟨rfl,hn⟩
    exact ⟨n,hn,rfl⟩
  · intro hf
    refine (hf.image Prod.snd).subset ?_
    intro n hn
    exact ⟨(0,n), ⟨rfl,hn⟩,rfl⟩

end Universal

theorem iss_upper : UpperBound PiThree ISS := by
  obtain ⟨p,hp,h⟩ := upper_iss
  exact ⟨p,hp,fun a ha => (h a ha.1.spec.1 ha.lip.continuous).trans
    (iss_iff ha.lip ha.2).symm⟩

theorem linear_upper : UpperBound SigmaTwo LinearGain := by
  obtain ⟨p,hp,h⟩ := upper_linear
  exact ⟨p,hp,fun a ha => (h a ha.1.spec.1 ha.lip.continuous).trans
    (linear_iff_sector ha.lip ha.2).symm⟩

theorem iss_reduction {g : ℕ → ℝ → ℝ} (h : ColumnEvidence Universal.W g)
    (hf : ∀ e, LocallyLipschitz (g e)) (hz : ∀ e, g e 0 = 0) (hi : ∀ e, Inward (g e)) :
    ∀ p, PiThree p → ∃ u : ℕ → ℕ, Computable u ∧ ∀ e, p e ↔ ISS (g (u e)) := by
  intro p hp
  obtain ⟨u,hu,hh⟩ := Universal.reduce_columns hp
  refine ⟨u,hu.to_comp,fun e => ?_⟩
  rw [hh e,iss_iff (hf _) (hz _),h.proper, and_iff_right (hi _)]

theorem linear_reduction {g : ℕ → ℝ → ℝ}
    (h : ∀ e, (∃ c : ℝ, 0 < c ∧ Sector (g e) c) ↔
      Set.Finite {q : ℕ × ℕ | Universal.W e q.1 q.2})
    (hf : ∀ e, LocallyLipschitz (g e)) (hz : ∀ e, g e 0 = 0) :
    ∀ p, SigmaTwo p → ∃ u : ℕ → ℕ, Computable u ∧ ∀ e, p e ↔ LinearGain (g (u e)) := by
  intro p hp
  obtain ⟨u,hu,hh⟩ := Universal.reduce_pairs hp
  exact ⟨u,hu.to_comp,fun e => (hh e).trans ((h _).symm.trans
    (linear_iff_sector (hf _) (hz _)).symm)⟩

/-- ISS remains Π₃-complete at every fixed overshoot strictly larger than one. -/
theorem iss_complete {K : ℝ} (hK : 1 < K) : Complete PiThree (Nominal K) ISS := by
  obtain ⟨Q,N,h⟩ := encode_relation Universal.w_enumerable
  obtain ⟨g,hg,hw⟩ := h.column_family hK
  exact ⟨iss_upper, g, hg.restricted, fun e => ⟨hg.zero e,hg.nominal e⟩,
    iss_reduction hw hg.restricted.locLip hg.zero hg.inward⟩

/-- The supplied nonlinear estimate does not decide existence of a linear gain. -/
theorem linear_complete {K : ℝ} (hK : 1 < K) :
    Complete SigmaTwo (Quadratic K 2 4) LinearGain := by
  obtain ⟨Q,N,h⟩ := encode_relation Universal.w_enumerable
  obtain ⟨g,hg,ht,hs,-⟩ := h.linear_family hK
  exact ⟨linear_upper, g, hg.restricted, fun e => ⟨hg.zero e,
    quadratic_of_threshold hK.le (by norm_num) (by norm_num)
      (hg.restricted.locLip e) (hg.zero e) (hg.nominal e) (ht e)⟩,
    linear_reduction hs hg.restricted.locLip hg.zero⟩

end Rates
