import Rates.ClassifyRate
import Rates.TypeTwo

/-!
# Oracle complexity of extracting rational exponential estimates

An instance carries proofs of the promises. An algorithm sees only the
expression code and the given oracle. In the lower bound it may return
any valid rational pair, with no requirement to optimize either constant.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Classical

variable {I : Type} {O : I → ℕ → ℕ} {D : Property}

def ValidRate (f : ℝ → ℝ) (q : QCode × QCode) :=
  1 ≤ val q.1 ∧ 0 < val q.2 ∧ Estimate f (val q.1) (val q.2)

def ComputesRates (O : I → ℕ → ℕ) (F : I → ℝ → ℝ) :=
  ∃ q : I → QCode × QCode, Given O q ∧ ∀ i, ValidRate (F i) (q i)

/-- Search the rational candidates (n+1, 1/(n+1)) using the halting
oracle to decide whether a violating chain exists. -/
theorem Decides.rates (h : Decides O (fun _ => Machine.Predicate)) {a : I → Expr}
    (hc : Given O (fun i => (a i).code)) (he : ∀ i, (a i).Everywhere)
    (hl : ∀ i, LocallyLipschitz (a i).eval) (hz : ∀ i, (a i).eval 0 = 0)
    (hg : ∀ i, GES (a i).eval) : ComputesRates O (fun i => (a i).eval) := by
  obtain ⟨P,hP,hs⟩ := estimate_counter
  let R (i : I) (_ : Unit) (n : ℕ) := ¬P ((a i).code, Rate.size n, Rate.decay n)
  have hh (i : I) (n : ℕ) :
      R i () n ↔ Estimate (a i).eval (val (Rate.size n)) (val (Rate.decay n)) :=
    hs _ (he i) (hl i) (hz i) _ _ (Rate.size_ge n) (Rate.decay_pos n)
  have ht : Primrec (fun z : Unit × ℕ => (Rate.size z.2,Rate.decay z.2)) :=
    (Rate.size_pr.comp .snd).pair (Rate.decay_pr.comp .snd)
  have hr : Algorithm O (fun i (z : Unit × ℕ) => decide (R i z.1 z.2)) := by
    have hb := (h.semi hP).comp (hc.read.pair (Algorithm.pr ht))
    exact (hb.map Primrec.not).of_eq (fun i z => by simp [R])
  obtain ⟨g,hg',hr'⟩ := Algorithm.find (O := O) (R := R) (hr.of_eq (fun _ _ => by simp)) (fun i _ => by
    obtain ⟨n,hn⟩ := (ges_candidates _).mp (hg i)
    exact ⟨n,(hh i n).mpr hn⟩)
  refine ⟨fun i => (Rate.size (g i ()),Rate.decay (g i ())),?_,
    fun i => ⟨Rate.size_ge _,Rate.decay_pos _,(hh i _).mp (hr' i ())⟩⟩
  exact (hg'.comp (Algorithm.const ())).map (Rate.size_pr.pair Rate.decay_pr)

namespace Extract

def Instance (D : Property) := {a : Expr // Domain a ∧ D a.eval ∧ GES a.eval}

def input (O : I → ℕ → ℕ) (D : Property) (i : I × Instance D) (n : ℕ) :=
  Nat.pair (O i.1 n) i.2.val.code

theorem oracle : Algorithm (input O D) (fun i => O i.1) := by
  have hp : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp .unpair
  exact (Algorithm.query.map hp).of_eq (fun _ _ => by simp [input])

theorem code : Given (input O D) (fun i => i.2.val.code) := by
  have hp : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp .unpair
  exact ((Algorithm.query.comp (Algorithm.const 0)).map hp).of_eq (fun _ _ => by simp [input])

end Extract

/-- Uniform extraction on the GES promise with additional assumption D. -/
def Extracts (O : I → ℕ → ℕ) (D : Property) :=
  ComputesRates (Extract.input O D) (fun i => i.2.val.eval)

theorem Decides.extracts (h : Decides O (fun _ => Machine.Predicate)) (D : Property) :
    Extracts O D := by
  have h' : Decides (Extract.input O D) (fun _ => Machine.Predicate) :=
    Algorithm.reindex h Prod.fst Extract.oracle
  exact h'.rates (a := fun i => i.2.val) Extract.code
    (fun i => i.2.property.1.1.spec.1) (fun i => i.2.property.1.lip)
    (fun i => i.2.property.1.2) (fun i => i.2.property.2.2)

/-- On a computably indexed family, the index becomes an ordinary input
to one oracle algorithm. No promise proof is needed to answer its queries. -/
theorem Extracts.specialize (h : Extracts O D) {a : ℕ → Expr}
    (ha : Primrec fun e => (a e).code)
    (hd : ∀ e, Domain (a e) ∧ D (a e).eval ∧ GES (a e).eval) :
    ∃ q : I → ℕ → QCode × QCode, Algorithm O q ∧ ∀ i e, ValidRate (a e).eval (q i e) := by
  obtain ⟨v,hv,hv'⟩ := h
  let s (i : I) (e : ℕ) : I × Extract.Instance D := (i, ⟨a e,hd e⟩)
  have hp : Algorithm O (fun i (z : ℕ × ℕ) => Extract.input O D (s i z.1) z.2) :=
    ((Algorithm.query.comp Algorithm.snd).pair
      (Algorithm.pr (ha.comp .fst))).map Primrec₂.natPair
  refine ⟨fun i e => v (s i e),?_,fun i e => hv' (s i e)⟩
  unfold Given at hv
  exact (hv.parameter s hp).comp (Algorithm.id.pair (Algorithm.const ()))

private theorem decides_of_bound {B : I → ℕ → ℕ} (hb : Algorithm O B)
    (h : ∀ i e n, Machine.First e n → n ≤ B i e) :
    Decides O (fun _ => Machine.Predicate) := by
  have hp : Primrec (fun z : ℕ × ℕ => if Machine.BoundedTrace z.1 z.2 then 1 else (0:ℕ)) := by
    have ht : PrimrecPred (fun z : ℕ × ℕ => Machine.BoundedTrace z.1 z.2) :=
      Machine.boundedTrace_primrecRel
    exact (Primrec.cond ht.decide (.const 1) (.const 0)).of_eq (fun _ => by simp)
  apply ((Algorithm.id.pair hb).map hp).of_eq
  intro i e
  have hm : Machine.BoundedTrace e (B i e) ↔ Machine.Predicate e := by
    refine ⟨Machine.boundedTrace_sound, fun he => ?_⟩
    obtain ⟨n,hn⟩ := (Machine.halts_iff_first e).mp he
    exact Machine.boundedTrace_mono (h i e n hn) hn.1
  simp [bit, hm]

/-- Any rational pair returned on the halting family bounds the first
successful finite computation. -/
theorem Extracts.decides (h : Extracts O D) (hd : ∀ f, Promises f → D f) :
    Decides O (fun _ => Machine.Predicate) := by
  obtain ⟨F,T,hF,hT,hf,ht⟩ := halt_estimates
  obtain ⟨a,ha,ha'⟩ := hF.codes
  have hvalid (e : ℕ) : Domain (a e) ∧ D (a e).eval ∧ GES (a e).eval := by
    unfold Domain
    rw [(ha' e).2]
    exact ⟨⟨(ha' e).1,(hf e).1⟩,hd _ (hf e).2.1,(hf e).2.2⟩
  obtain ⟨q,hq,hv⟩ := h.specialize ha hvalid
  apply decides_of_bound (hq.map hT)
  intro i e n hn
  have hs := hv i e
  rw [(ha' e).2] at hs
  exact ht e n hn _ _ hs.1 hs.2.1 hs.2.2

/-- Corollary 4. Rational rate extraction has exactly the degree of the
halting problem, both on the GES promise alone and with the extra promises. -/
theorem extract_iff (hd : ∀ f, Promises f → D f) :
    Extracts O D ↔ Decides O (fun _ => Machine.Predicate) :=
  ⟨fun h => h.decides hd, fun h => h.extracts D⟩

theorem extract_ges_iff :
    Extracts O (fun _ => True) ↔ Decides O (fun _ => Machine.Predicate) :=
  extract_iff (fun _ _ => trivial)

theorem extract_promises_iff :
    Extracts O Promises ↔ Decides O (fun _ => Machine.Predicate) :=
  extract_iff (fun _ h => h)

theorem halting_oracle_extracts (D : Property) :
    Extracts (fun (_ : Unit) => bit Machine.Predicate) D :=
  Decides.extracts (show Decides _ _ from Algorithm.query) _

theorem no_extraction (hd : ∀ f, Promises f → D f) : ¬Extracts NoOracle D := by
  intro h
  have hb := (h.decides hd)
  unfold Decides at hb
  exact Machine.predicate_not_computable ((bit_computable _).mp (hb.ordinary () (.const 0)))

/-- Even a partial recursive program that is required to halt only on
the promised inputs cannot return valid rational rates on all of them. -/
theorem no_partrec_extractor :
    ¬∃ p : ℕ →. QCode × QCode, Partrec p ∧
      ∀ a : Expr, Domain a → Promises a.eval → GES a.eval →
        ∃ q ∈ p a.code, ValidRate a.eval q := by
  rintro ⟨p,hp,h⟩
  have he (x : Unit × Extract.Instance Promises) :=
    h x.2.val x.2.property.1 x.2.property.2.1 x.2.property.2.2
  choose q hq hv using he
  apply no_extraction (D := Promises) (fun _ h => h)
  refine ⟨q,?_,hv⟩
  have hc : Given (Extract.input NoOracle Promises) (fun x => x.2.val.code) := Extract.code
  exact Algorithm.finish hc hp (fun x _ => hq x)

end Rates
