import Rates.TypeTwo
import Rates.FastColumn
import Rates.Hierarchy
import Rates.Upper
import Rates.Universal
import Rates.Encoding

/-! # Uniform reductions between c.e. sets and gains -/
noncomputable section
namespace Rates
open Scalar Scalar.Numeric Classical

structure Entries (A : ℕ → ℕ → Prop) (U : ℕ → ℕ → ℕ → Prop) : Prop where
  pr : PrimrecPred fun z : ℕ × ℕ × ℕ => U z.1 z.2.1 z.2.2
  mem : ∀ e j, A e j ↔ ∃ n, U e j n
  unique : ∀ e j n m, U e j n → U e j m → n=m

variable {A : ℕ → ℕ → Prop} {U : ℕ → ℕ → ℕ → Prop} {g : ℕ → ℝ → ℝ} {I : Type}
  {O : I → ℕ → ℕ} {k : I → ℕ}

namespace Entries
theorem finite (h : Entries A U) (e j : ℕ) : Set.Finite {n | U e j n} :=
  Set.Subsingleton.finite fun {n} hn {m} hm => h.unique e j n m hn hm

theorem decides (h : Entries A U) (hh : ColumnEvidence U g) (hk : Given O k)
    (hc : ComputesGain O fun i => g (k i)) : Decides O (fun i => A (k i)) := by
  obtain ⟨γ,hγ,hg⟩ := hc
  obtain ⟨b,hb,hs⟩ := hγ.integer
  obtain ⟨C,_,hit⟩ := hh.hit
  let R (n : ℕ) (e : ℕ) := U e.unpair.1 e.unpair.2 n
  have hr : PrimrecRel R := h.pr.comp
    ((Primrec.fst.comp (Primrec.unpair.comp .snd)).pair ((Primrec.snd.comp (Primrec.unpair.comp .snd)).pair .fst))
  have ht := hr.exists_lt
  have ha := hb.many_one (Primrec.nat_mul.comp (.const C) (Primrec.nat_add.comp (.const 1) .id))
  have hd := (ha.pair ((hk.read.pair Algorithm.id).map Primrec₂.natPair)).map
    (Primrec.ite ht (.const (1:ℕ)) (.const 0))
  unfold Decides
  refine hd.of_eq fun i j => ?_
  have hm : A (k i) j ↔ ∃ n < b i (C*(1+j)), U (k i) j n := by
    rw [h.mem]
    refine ⟨fun ⟨n,hn⟩ => ⟨n,?_,hn⟩,fun ⟨n,_,hn⟩ => ⟨n,hn⟩⟩
    obtain ⟨s,hns,hf⟩ := hit _ _ _ hn
    have hh' : |g (k i) s| ≤ ((C*(1+j) : ℕ):ℝ) := by push_cast; exact hf
    have hm := (hg i).kinf.2.2.1.monotoneOn
      (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hh'
    exact_mod_cast ((hns.trans (le_abs_self s)).trans ((hg i).hold s)).trans_lt
      (hm.trans_lt (hs i _))
  simp [bit,hm,R]


private theorem record (h : Entries A U) {b : ℕ × ℕ × ℕ →. ℕ} (hb : Partrec b)
    (hd : ∀ e j n, U e j n → (b (e,j,n)).Dom)
    (hk : Given O k) (ha : Decides O (fun i => A (k i))) :
    ∃ w : I → ℕ → ℕ, Algorithm O w ∧ ∀ i j n, U (k i) j n → w i j ∈ b (k i,j,n) := by
  let stage (p : ℕ × ℕ) := Nat.rfind fun n => Part.some (decide (U p.1 p.2 n))
  have hu : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => U z.1.1 z.1.2 z.2) :=
    h.pr.comp ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd))
  have hs : Partrec stage := Partrec.rfind hu.decide.to_comp.partrec
  have ht (e j n : ℕ) (hn : U e j n) : n ∈ stage (e,j) := by
    refine Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (decide_eq_true hn).symm,fun {m} hm =>
      Part.mem_some_iff.mpr (decide_eq_false (fun hh => hm.ne (h.unique e j m n hh hn))).symm⟩
  let read (p : ℕ × ℕ) := (stage p).bind fun n => b (p.1,p.2,n)
  have hread : Partrec read := hs.bind
    (hb.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))).to₂
  let probe (z : ℕ × ℕ × ℕ)  : Part ℕ := z.1.casesOn (Part.some 0) fun _ => read z.2
  have hp : Partrec probe :=
    Partrec.nat_casesOn_right .fst (.const _) (hread.comp (Computable.snd.comp .fst)).to₂
  have hw (i : I) (j : ℕ) : ∃ m, m ∈ probe (bit (A (k i)) j,k i,j) ∧
      ∀ n, U (k i) j n → m ∈ b (k i,j,n) := by
    by_cases he : A (k i) j
    · obtain ⟨n,hn⟩ := (h.mem _ _).mp he
      obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp (hd _ _ _ hn)
      rw [bit,ite_eq_left he]
      exact ⟨m,Part.mem_bind_iff.mpr ⟨n,ht _ _ _ hn,hm⟩,fun n' hn' => h.unique _ _ n n' hn hn' ▸ hm⟩
    · rw [bit,ite_eq_right he]
      exact ⟨0,Part.mem_some _, fun n hn => (he ((h.mem _ _).mpr ⟨n,hn⟩)).elim⟩
  choose w hw hw' using hw
  exact ⟨w,(Algorithm.pair ha (hk.read.pair Algorithm.id)).finish hp hw,hw'⟩

private theorem sums {w : I → ℕ → ℕ} (h : Algorithm O w) :
    Algorithm O (fun i (n : ℕ) => ∑ j ∈ Finset.range n, w i j) := by
  have hs : Algorithm O (fun i (x : Unit × ℕ × ℕ) => x.2.2 + w i x.2.1) :=
    ((Algorithm.snd.comp .snd).pair (h.comp (.comp .fst .snd))).map Primrec.nat_add
  have hu := (Algorithm.loop (.const 0) hs).comp ((Algorithm.const ()).pair .id)
  refine hu.of_eq fun i n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,← ih]

theorem tail (h : Entries A U) (hh : ColumnEvidence U g) (hk : Given O k)
    (ha : Decides O fun i => A (k i)) : ComputesTail O fun i => g (k i) := by
  obtain ⟨b,hb,hd,hr⟩ := hh.recover
  obtain ⟨w,hw,hm⟩ := h.record hb hd hk ha
  let B (i : I) (M : ℕ) := 8*(M+1) + ∑ j ∈ Finset.range (8*M+1), w i j
  have hs : Algorithm O B := ((Algorithm.pr (Primrec.nat_mul.comp (.const 8) Primrec.succ)).pair
    ((sums hw).many_one (Primrec.succ.comp (Primrec.nat_mul.comp (.const 8) .id)))).map Primrec.nat_add
  refine ⟨B,hs,fun i M x hx => ?_⟩
  by_contra! ht
  have hl : 8*(M+1) ≤ B i M := Nat.le_add_right _ _
  obtain ⟨j,n,m,hu,hmem,hj,hx'⟩ := hr _ _ _ ht ((by exact_mod_cast hl : 8*((M:ℝ)+1) ≤ (B i M:ℝ)).trans hx)
  have he := Part.mem_unique hmem (hm _ _ _ hu)
  have hle := Finset.single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr
    (show j < 8*M+1 by omega))
  have hbad : B i M ≤ m+1 := by exact_mod_cast hx.trans hx'
  unfold B at hbad
  omega
end Entries

/-- Both transformations work whenever the parameter is given.
The oracle can vary with the parameter. -/
def Realizes (A : ℕ → ℕ → Prop) (g : ℕ → ℝ → ℝ) : Prop :=
  ∀ {J : Type} {P : J → ℕ → ℕ} {e : J → ℕ}, Given P e →
    (ComputesGain P (fun j => g (e j)) ↔ Decides P (fun j => A (e j)))

theorem Entries.realizes (h : Entries A U) (hh : ColumnEvidence U g)
    (hl : ∀ e, LocallyLipschitz (g e)) (h0 : ∀ e, g e 0 = 0) (hi : ∀ e, Inward (g e))
    {a : ℕ → Expr} (ha : Primrec fun e => (a e).code)
    (he : ∀ e, (a e).Everywhere ∧ (a e).eval = g e) :
    (∀ e, ISS (g e)) ∧ Realizes A g := by
  refine ⟨fun e => (iss_iff (hl e) (h0 e)).mpr ⟨hi e,(hh.proper e).mpr (h.finite e)⟩,?_⟩
  intro J P e hk
  refine ⟨h.decides hh hk,fun hdec => ?_⟩
  have hc : Given P (fun j => (a (e j)).code) := Algorithm.map hk ha
  have ht := h.tail hh hk hdec
  have eq : (fun j => g (e j)) = (fun j => (a (e j)).eval) :=
    funext fun j => (he _).2.symm
  rw [eq] at ht ⊢
  exact ht.gain hc (fun j => (he _).1)
    (fun j => by rw [(he _).2]; exact hl _) (fun j => by rw [(he _).2]; exact h0 _)
    (fun j => by rw [(he _).2]; exact hi _)

theorem Realizes.iff_oracle (h : Realizes A g) (e : ℕ) (X : ℕ → ℕ) :
    ComputesGain (fun _ : Unit => X) (fun _ => g e) ↔
    Decides (fun _ : Unit => X) (fun _ => A e) :=
  h (e := fun _ : Unit => e) (Algorithm.const _)

theorem Realizes.iff_computable (h : Realizes A g) (e : ℕ) :
    ComputableGain (g e) ↔ ComputablePred (A e) := by
  rw [← bit_computable]
  exact (h.iff_oracle e (fun _ => 0)).trans
    ⟨fun h => Algorithm.ordinary h () (.const _),fun h => Algorithm.base h⟩

theorem degree {K : ℝ} (hK : 1 < K) (hA : Scalar.Enumerable A) :
    ∃ g, FastFamily g K ∧ (∀ e, ISS (g e)) ∧ Realizes A g := by
  obtain ⟨U,hu,hmem,huniq⟩ := first_entry hA
  have h : Entries A U := ⟨hu,hmem,huniq⟩
  obtain ⟨Q,N,hq⟩ := encode_relation (U := U) hu.computablePred.to_re
  obtain ⟨g,hg,hh⟩ := hq.column_family hK
  obtain ⟨a,ha,he⟩ := hg.restricted.codes
  exact ⟨g,hg,h.realizes hh hg.restricted.locLip hg.zero hg.inward ha
    (fun e => ⟨(he e).1.spec.1,(he e).2⟩)⟩


theorem Realizes.reduction (h : Realizes Universal.U g) :
    ∀ p, SigmaThree p → ∃ u : ℕ → ℕ, Computable u ∧ ∀ e, p e ↔ ComputableGain (g (u e)) := by
  intro p hp
  obtain ⟨B,hB,hb⟩ := rec_sections hp
  obtain ⟨u,hu,he⟩ := Universal.universal hB
  refine ⟨u,hu.to_comp,fun e => ?_⟩
  rw [h.iff_computable,hb,show B e = Universal.U (u e) by funext j; exact propext (he e j)]

theorem uniform_gain {a : I → Expr} (hc : Given O fun i => (a i).code)
    (he : ∀ i, (a i).Everywhere) (hl : ∀ i, LocallyLipschitz (a i).eval)
    (hz : ∀ i, (a i).eval 0 = 0) (hi : ∀ i, ISS (a i).eval)
    (ho : Decides O fun _ => Machine.Predicate) : ComputesGain O fun i => (a i).eval := by
  obtain ⟨bad,hb,hs⟩ := tail_counter
  have hp (i : I) := (iss_iff (hl i) (hz i)).mp (hi i)
  apply ComputesTail.gain hc he hl hz (fun i => (hp i).1)
  let R (i : I) (M n : ℕ) := ¬ bad ((a i).code,M,n)
  have halg := (ho.semi hb).comp (hc.read.pair (Algorithm.id (α := ℕ × ℕ)))
  have hm : Algorithm O (fun i (z : ℕ × ℕ) => @decide (R i z.1 z.2) (propDecidable _)) :=
    (halg.map Primrec.not).of_eq fun i z => by simp [R]
  obtain ⟨B,hB,hB'⟩ := Algorithm.find (R := R) hm (fun i M => by
    obtain ⟨n,hn⟩ := (hp i).2 M
    exact ⟨n,(hs _ (he i) (hl i).continuous _ _).mpr hn⟩)
  exact ⟨B,hB, fun i M => (hs _ (he i) (hl i).continuous _ _).mp (hB' i M)⟩

end Rates
