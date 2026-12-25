import Rates.Oracle
import Rates.ForcedEffective
import Rates.Forced

/-! # Type-two evaluation of gains, uniform in a family of oracles -/
noncomputable section
namespace Rates
open Scalar Scalar.Numeric Classical Encodable
variable {I : Type} {O : I → ℕ → ℕ} {γ F : I → ℝ → ℝ}

structure Argument where
  x : ℝ
  hx : 0 ≤ x
  q : ℕ → QCode
  name : Name x q

def readName (O : I → ℕ → ℕ) (p : I × Argument) (n : ℕ) :=
  Nat.pair (O p.1 n) (encode (p.2.q n))

def TypeTwo (O : I → ℕ → ℕ) (γ : I → ℝ → ℝ) :=
  ∃ v, Algorithm (readName O) v ∧ ∀ p : I × Argument, Name (γ p.1 p.2.x) (v p)

def ComputesGain (O : I → ℕ → ℕ) (F : I → ℝ → ℝ) :=
  ∃ γ, TypeTwo O γ ∧ ∀ i, Gain (F i) (γ i)

def ComputesTail (O : I → ℕ → ℕ) (F : I → ℝ → ℝ) :=
  ∃ B, Algorithm O B ∧ ∀ i, Tail (F i) (B i)

def Given {α : Type} [Primcodable α] (O : I → ℕ → ℕ) (x : I → α) :=
  Algorithm O (fun i (_ : Unit) => x i)

theorem Given.read {α β : Type} [Primcodable α] [Primcodable β] {x : I → α}
    (h : Given O x) : Algorithm O (fun i (_ : β) => x i) :=
  by unfold Given at h; exact h.comp (.const ())

theorem read_first : Algorithm (readName O) (fun p => O p.1) := by
  have h : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp .unpair
  exact (Algorithm.query.map h).of_eq fun _ _ => by simp [readName]

theorem read_second : Algorithm (readName O) (fun p => p.2.q) := by
  have h : Primrec fun n : ℕ => (decode (α := QCode) n.unpair.2).getD default :=
    Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.snd.comp .unpair))
  exact (Algorithm.query.map h).of_eq fun _ _ => by simp only [readName,Nat.unpair_pair,Encodable.encodek,Option.getD_some]

def argNat (n : ℕ) : Argument := ⟨n,by positivity,fun _ => natQ n,fun m => by simp⟩

theorem TypeTwo.integer (h : TypeTwo O γ) :
    ∃ b : I → ℕ → ℕ, Algorithm O b ∧ ∀ i (n : ℕ), γ i n < (b i n:ℝ) := by
  obtain ⟨v,hv,h⟩ := h
  have hh := hv.parameter (P := O) (fun i n => (i,argNat n))
    (((Algorithm.query.comp Algorithm.snd).pair
      (Algorithm.pr (Primrec.encode.comp (natQ_pr.comp .fst)))).map Primrec₂.natPair)
  have hval := hh.comp (Algorithm.id.pair (.const 0))
  refine ⟨_,hval.map (Primrec.nat_add.comp .fst (.const 2)),fun i n => ?_⟩
  have hn := h (i,argNat n) 0
  change |val (v (i,argNat n) 0) - γ i n| ≤ 1/(2:ℝ)^0 at hn
  simp only [pow_zero,div_one,abs_le] at hn
  push_cast
  linarith [hn.1,GainPolygon.val_upper (v (i,argNat n) 0)]

theorem ComputesGain.tail (h : ComputesGain O F) : ComputesTail O F := by
  obtain ⟨γ,hγ,hg⟩ := h
  obtain ⟨b,hb,hh⟩ := hγ.integer
  refine ⟨b,hb,fun i n x hx => ?_⟩
  by_contra! ht
  have hlt := (hg i).kinf.2.2.1 (Set.mem_Ici.mpr (abs_nonneg _))
    (Set.mem_Ici.mpr (Nat.cast_nonneg _)) ht
  exact (lt_irrefl _) (((hg i).hold x).trans_lt (hlt.trans ((hh i n).trans_le hx)))

theorem TypeTwo.of_exact {V : I → QCode → QCode}
    (hγ : ∀ i, KInf (γ i)) (hv : Algorithm O V)
    (he : ∀ i q, 0 ≤ val q → val (V i q) = γ i (val q)) : TypeTwo O γ := by
  obtain ⟨L,H,hL,hH,hn,h⟩ := name_eval
  let input (p : I × Argument) (m : ℕ) := (m,p.2.q m)
  let low (p : I × Argument) (m : ℕ) := V p.1 (L (input p m))
  let high (p : I × Argument) (m : ℕ) := V p.1 (H (input p m))
  have hh := hv.reindex Prod.fst read_first
  have hl : Algorithm (readName O) low := hh.comp ((Algorithm.id.pair read_second).map hL)
  have hu : Algorithm (readName O) high := hh.comp ((Algorithm.id.pair read_second).map hH)
  let R (p : I × Argument) (n m : ℕ) :=
    ltQ (subQ (high p m) (low p m)) (GainSearch.eps n)
  have hs (p : I × Argument) (n m : ℕ) : R p n m ↔
      γ p.1 (val (H (input p m))) - γ p.1 (val (L (input p m))) < 1/(2:ℝ)^n := by
    unfold R high low
    rw [ltQ_iff,sub_val,GainSearch.eps_val,he _ _ (hn _).1,he _ _ (hn _).2]
  have hr : Algorithm (readName O) (fun p (z : ℕ × ℕ) => decide (R p z.1 z.2)) := by
    have hdiff := ((hu.pair hl).map subQ_pr).comp (Algorithm.snd (α := ℕ))
    exact (hdiff.pair (Algorithm.pr (GainSearch.eps_pr.comp .fst))).map ltQ_pr.decide
  have hw (p : I × Argument) (n : ℕ) := h _ (hγ p.1) _ p.2.hx _ p.2.name n
  obtain ⟨m,hm,hm'⟩ := Algorithm.find (O := readName O) (R := R) (hr.of_eq (fun _ _ => by simp)) (fun p n => by
    obtain ⟨m,hme⟩ := (hw p n).1
    exact ⟨m,(hs _ _ _).mpr hme⟩)
  refine ⟨_,hl.comp hm,fun p n => ?_⟩
  unfold low
  rw [he _ _ (hn _).1]
  exact (hw p n).2 _ ((hs _ _ _).mp (hm' p n))

theorem ComputesTail.realize {a : I → Expr} (hc : Given O fun i => (a i).code)
    (he : ∀ i, (a i).Everywhere) (hl : ∀ i, LocallyLipschitz (a i).eval)
    (h0 : ∀ i, (a i).eval 0 = 0) (hin : ∀ i, Inward (a i).eval)
    (h : ComputesTail O fun i => (a i).eval) :
    ∃ γ, TypeTwo O γ ∧ ∀ i, Gain (a i).eval (γ i) ∧
      ∀ K c : ℝ, 1 ≤ K → 0 < c → Estimate (a i).eval K c →
        ForcedEstimate (a i).eval (fun r t => K * Real.exp (-(c/2) * t) * r) (γ i) := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨r,hr,hs⟩ := delta_search
  choose d hd hd' using fun i => hs _ (he i) (hl i).continuous (hin i) (B i)
  have hδ : Algorithm O d :=
    (hc.read.pair ((hB.comp (.const 2)).pair .id)).finish hr hd'
  choose γ hγ ht hv using fun i => gain_interpolation (hb i) (hd i)
  have hm : Primrec fun q : QCode => q.2.2+3 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (.const 3)
  have hn : Primrec fun q : QCode => 2*q.1+6 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst) (.const 6)
  have evalAlg := (Algorithm.id.pair ((hδ.tabulate.many_one hm).pair
    (hB.tabulate.many_one hn))).map gainEval_pr
  exact ⟨γ,TypeTwo.of_exact hγ evalAlg hv,fun i =>
    ⟨gain_of_threshold (hl i) (h0 i) (hin i) (hγ i) (ht i),
    fun _ _ => gain_exp_of_threshold (hl i) (h0 i) (hin i) (hγ i) (ht i)⟩⟩


theorem ComputesTail.gain {a : I → Expr} (hc : Given O fun i => (a i).code)
    (he : ∀ i, (a i).Everywhere) (hl : ∀ i, LocallyLipschitz (a i).eval)
    (h0 : ∀ i, (a i).eval 0 = 0) (hin : ∀ i, Inward (a i).eval)
    (h : ComputesTail O fun i => (a i).eval) : ComputesGain O fun i => (a i).eval := by
  obtain ⟨γ,hγ,hh⟩ := h.realize hc he hl h0 hin
  exact ⟨γ,hγ,fun i => (hh i).1⟩

def NoOracle (_ : Unit) (_ : ℕ) := 0

def ComputableGain (f : ℝ → ℝ) := ComputesGain NoOracle (fun _ => f)

theorem computable_gain_iff {a : Expr} (he : a.Everywhere) (hl : LocallyLipschitz a.eval)
    (h0 : a.eval 0 = 0) :
    ComputableGain a.eval ↔ Inward a.eval ∧ ∃ B, Computable B ∧ Tail a.eval B := by
  constructor
  · intro h
    obtain ⟨B,hB,hb⟩ := ComputesGain.tail h
    obtain ⟨_,_,hg⟩ := h
    exact ⟨(hg ()).inward hl h0,B (),hB.ordinary () (.const 0),hb ()⟩
  · rintro ⟨hi,B,hB,hb⟩
    exact ComputesTail.gain (a := fun _ : Unit => a) (Algorithm.const _)
      (fun _ => he) (fun _ => hl) (fun _ => h0) (fun _ => hi)
      ⟨fun _ => B,.base hB,fun _ => hb⟩

end Rates
