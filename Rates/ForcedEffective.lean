import Rates.Compact
import Rates.ForcedInterpolation

/-!
# Uniform construction and evaluation of gains

A compact test on each of two intervals finds a rational threshold.
A real name gives enclosing rational intervals. Continuity and
monotonicity make the image widths an effective stopping test.
-/

namespace Rates
open Scalar Scalar.Numeric Scalar.Expr.Compiler Scalar.CompactTests Set Filter
open scoped Topology

def Name (x : ℝ) (q : ℕ → QCode) := ∀ n, |val (q n) - x| ≤ 1/(2:ℝ)^n

namespace GainSearch

def eps (n : ℕ) := invQ (natQ (2^n))

theorem eps_pr : Primrec eps := invQ_pr.comp (natQ_pr.comp GainPolygon.pow2_pr)
theorem eps_val (n : ℕ) : val (eps n) = 1/(2:ℝ)^n := by simp [eps]

def clip (q : QCode) := if ltQ q (natQ 0) then natQ 0 else q

theorem clip_pr : Primrec clip := Primrec.ite (ltQ_pr.comp .id (.const _)) (.const _) .id
theorem clip_val (q : QCode) : val (clip q) = max 0 (val q) := by
  unfold clip
  split
  · rename_i h
    simp [ltQ_iff] at h
    simp [max_eq_left h.le]
  · rename_i h
    simp [ltQ_iff] at h
    rw [max_eq_right h]

def lower (z : ℕ × QCode) := clip (subQ z.2 (eps z.1))
def upper (z : ℕ × QCode) := clip (addQ z.2 (eps z.1))

theorem lower_pr : Primrec lower := clip_pr.comp (subQ_pr.comp .snd (eps_pr.comp .fst))
theorem upper_pr : Primrec upper := clip_pr.comp (addQ_pr.comp .snd (eps_pr.comp .fst))

theorem nonneg (z) : 0 ≤ val (lower z) ∧ 0 ≤ val (upper z) := by
  rw [lower, upper, clip_val, clip_val]
  exact ⟨le_max_left _ _, le_max_left _ _⟩

theorem encloses {x : ℝ} {q : ℕ → QCode} (hx : 0 ≤ x) (hq : Name x q) (m : ℕ) :
    val (lower (m,q m)) ≤ x ∧ x ≤ val (upper (m,q m)) := by
  simp only [lower,upper,clip_val,sub_val,add_val,eps_val]
  obtain ⟨ha,hb⟩ := abs_le.mp (hq m)
  exact ⟨max_le hx (by linarith), le_max_of_le_right (by linarith)⟩

theorem limit {x : ℝ} {q : ℕ → QCode} (hx : 0 ≤ x) (hq : Name x q) :
      Tendsto (fun m => val (lower (m,q m))) atTop (𝓝[Ici 0] x) ∧
      Tendsto (fun m => val (upper (m,q m))) atTop (𝓝[Ici 0] x) := by
  have he : Tendsto (fun m => 1/(2:ℝ)^m) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  have ht : Tendsto (fun m => val (q m)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) hq he
  constructor
  · exact tendsto_nhdsWithin_iff.mpr ⟨
      (by simpa only [lower, clip_val, sub_val, eps_val, sub_zero, max_eq_right hx] using
        ((tendsto_const_nhds (x := (0:ℝ))).max (ht.sub he))),
      (Eventually.of_forall fun _ => (nonneg _).1)⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨
      (by simpa only [upper, clip_val, add_val, eps_val, add_zero, max_eq_right hx] using
        ((tendsto_const_nhds (x := (0:ℝ))).max (ht.add he))),
      (Eventually.of_forall fun _ => (nonneg _).2)⟩

end GainSearch

open GainSearch

theorem name_eval :
    ∃ L H : ℕ × QCode → QCode, Primrec L ∧ Primrec H ∧
      (∀ z, 0 ≤ val (L z) ∧ 0 ≤ val (H z)) ∧
      ∀ γ, KInf γ → ∀ x, 0 ≤ x → ∀ q, Name x q → ∀ n : ℕ,
        (∃ m, γ (val (H (m,q m))) - γ (val (L (m,q m))) < 1/(2:ℝ)^n) ∧
        ∀ m, γ (val (H (m,q m))) - γ (val (L (m,q m))) < 1/(2:ℝ)^n →
          |γ (val (L (m,q m))) - γ x| ≤ 1/(2:ℝ)^n := by
  refine ⟨lower,upper,lower_pr,upper_pr,nonneg,fun γ hg x hx q hq n => ⟨?_, ?_⟩⟩
  · obtain ⟨hl,hh⟩ := limit hx hq
    have hc := (hg.2.1 x hx).tendsto
    have h := (hc.comp hh).sub (hc.comp hl)
    rw [sub_self] at h
    exact (h.eventually (gt_mem_nhds (show 0 < 1/(2:ℝ)^n by positivity))).exists
  · intro m hm
    obtain ⟨hl,hh⟩ := encloses hx hq m
    have h1 := hg.2.2.1.monotoneOn (nonneg (m,q m)).1 hx hl
    have h2 := hg.2.2.1.monotoneOn hx (nonneg (m,q m)).2 hh
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith


namespace GainSearch

abbrev Arg := ℕ × ℕ × ℕ

def cand (n : ℕ) := Denumerable.ofNat QCode n.unpair.1
def hi (z : Arg) := natQ (1 + z.2.1)
def lo (z : Arg) := mulQ (hi z) (eps z.2.2)
def margin (q : QCode) := mulQ (natQ 2) q
def test (c : ℕ) (q : QCode) :=
  bin 3 (bin 4 c c) (rat (mulQ (margin q) (margin q))).code

theorem cand_pr : Primrec cand :=
  (Primrec.ofNat _).comp (Primrec.fst.comp Primrec.unpair)
theorem hi_pr : Primrec hi :=
  natQ_pr.comp (Primrec.nat_add.comp (.const _) (Primrec.fst.comp .snd))
theorem lo_pr : Primrec lo :=
  mulQ_pr.comp hi_pr (eps_pr.comp (Primrec.snd.comp .snd))
theorem margin_pr : Primrec margin := mulQ_pr.comp (.const _) .id
theorem test_pr : Primrec₂ test :=
  (bin_pr 3).comp₂ ((bin_pr 4).comp₂ .left .left)
    (rat_pr.comp₂ (mulQ_pr.comp₂ (margin_pr.comp₂ .right) (margin_pr.comp₂ .right)))

def ok (C : CompactTest) (z : Arg) (n : ℕ) : Prop :=
  ltQ (natQ 0) (cand n) ∧ ltQ (cand n) (eps z.2.2) ∧
    C.pass (test z.1 (cand n), lo z, hi z) n.unpair.2.unpair.1 ∧
    C.pass (test z.1 (cand n), negQ (hi z), negQ (lo z)) n.unpair.2.unpair.2

theorem ok_pr (C : CompactTest) : PrimrecRel (ok C) := by
  have hw : Primrec (fun p : Arg × ℕ => p.2.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp .snd))
  have hq : Primrec (fun p : Arg × ℕ => cand p.2) := cand_pr.comp .snd
  have ht := test_pr.comp (Primrec.fst.comp .fst) hq
  have hl : Primrec (fun p : Arg × ℕ => lo p.1) := lo_pr.comp .fst
  have hr : Primrec (fun p : Arg × ℕ => hi p.1) := hi_pr.comp .fst
  exact (ltQ_pr.comp (.const _) hq).and
    ((ltQ_pr.comp hq (eps_pr.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))).and
      ((C.pr.comp (ht.pair (hl.pair hr)) (Primrec.fst.comp hw)).and
        (C.pr.comp (ht.pair ((negQ_pr.comp hr).pair (negQ_pr.comp hl))) (Primrec.snd.comp hw))))

theorem ends (b i : ℕ) :
    0 < (1 + (b:ℝ))/2^i ∧ (1 + (b:ℝ))/2^i ≤ 1 + (b:ℝ) := by
  refine ⟨by positivity, div_le_self (by positivity) (one_le_pow₀ (by norm_num))⟩

theorem hi_val (z : Arg) : val (hi z) = 1 + (z.2.1:ℝ) := by simp [hi]
theorem lo_val (z : Arg) : val (lo z) = (1 + (z.2.1:ℝ))/2^z.2.2 := by
  rw [lo, mul_val, hi_val, eps_val, mul_one_div]

theorem test_spec (C : CompactTest) {a : Expr} (ha : a.Everywhere)
    {q : QCode} (hq : 0 < val q) (l r : QCode) (hl : val l ≤ val r) :
    (∃ n, C.pass (test a.code q,l,r) n) ↔
      ∀ x ∈ Icc (val l) (val r), 2 * val q < |a.eval x| := by
  let g := Expr.sub (.mul a a) (rat (mulQ (margin q) (margin q)))
  have hg : g.Everywhere := fun x => ⟨⟨ha x, ha x⟩, rat_defined _ _⟩
  change (∃ n, C.pass (g.code,l,r) n) ↔ _
  rw [C.spec g hg l r hl]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  simp only [g, Expr.eval, rat_eval, mul_val, margin, nat_val, Nat.cast_ofNat, sub_pos, ← sq]
  rw [← sq_abs (a.eval x)]
  exact sq_lt_sq₀ (by positivity) (abs_nonneg _)

theorem ok_sound (C : CompactTest) {a : Expr} (ha : a.Everywhere)
    {b i n : ℕ} (h : ok C (a.code,b,i) n) :
    0 < val (cand n) ∧ val (cand n) ≤ 1/(2:ℝ)^i ∧
      ∀ x : ℝ, (1+(b:ℝ))/2^i ≤ |x| → |x| ≤ 1+(b:ℝ) → 2 * val (cand n) ≤ |a.eval x| := by
  obtain ⟨h0,h1,hp,hn⟩ := h
  have hq : 0 < val (cand n) := by simpa [ltQ_iff] using h0
  refine ⟨hq, le_of_lt (by simpa [ltQ_iff, eps_val] using h1), fun x hx hy => ?_⟩
  have hl : val (lo (a.code,b,i)) ≤ val (hi (a.code,b,i)) := by
    rw [lo_val,hi_val]
    exact (ends b i).2
  rcases le_total 0 x with h|h
  · apply ((test_spec C ha hq _ _ hl).mp ⟨_,hp⟩ x _).le
    rw [abs_of_nonneg h] at hx hy
    rw [lo_val,hi_val]
    exact ⟨hx,hy⟩
  · apply ((test_spec C ha hq _ _ (by rw [neg_val,neg_val]; exact neg_le_neg hl)).mp ⟨_,hn⟩ x _).le
    rw [abs_of_nonpos h] at hx hy
    simp only [neg_val,lo_val,hi_val,mem_Icc]
    constructor <;> linarith

end GainSearch


namespace GainSearch

theorem ok_exists (C : CompactTest) {a : Expr} (ha : a.Everywhere)
    (hc : Continuous a.eval) (hiw : Inward a.eval) (b i : ℕ) : ∃ n, ok C (a.code,b,i) n := by
  let l := lo (a.code,b,i)
  let r := hi (a.code,b,i)
  have hl : 0 < val l := by unfold l; rw [lo_val]; exact (ends b i).1
  have hlr : val l ≤ val r := by
    unfold l r
    rw [lo_val,hi_val]
    exact (ends b i).2
  let S := Icc (val l) (val r) ∪ Icc (val (negQ r)) (val (negQ l))
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    (show S.Nonempty from ⟨val l, Or.inl (left_mem_Icc.mpr hlr)⟩) hc.abs.continuousOn
  have hx0 : x ≠ 0 := by
    rcases hx with hp|hn
    · exact (hl.trans_le hp.1).ne'
    · rw [neg_val,neg_val] at hn
      exact (hn.2.trans_lt (neg_neg_of_pos hl)).ne
  have hfloor : 0 < |a.eval x| := abs_pos.mpr fun hz => by
    have h := hiw x hx0
    rw [hz,mul_zero] at h
    exact lt_irrefl _ h
  obtain ⟨q,hq,hq'⟩ := rational_between
    (lt_min (show 0 < val (eps i) by rw [eps_val]; positivity) (half_pos hfloor))
  have bound (y : ℝ) (hy : y ∈ S) : 2 * val q < |a.eval y| := by
    have hh : |a.eval x| ≤ |a.eval y| := hmin hy
    linarith [(lt_min_iff.mp hq').2]
  obtain ⟨p,hp⟩ := (test_spec C ha hq l r hlr).mpr (fun y hy => bound y (Or.inl hy))
  obtain ⟨n,hn⟩ := (test_spec C ha hq (negQ r) (negQ l)
    (by rw [neg_val,neg_val]; exact neg_le_neg hlr)).mpr (fun y hy => bound y (Or.inr hy))
  refine ⟨Nat.pair (Encodable.encode q) (Nat.pair p n), ?_⟩
  simp only [ok,cand,Nat.unpair_pair,Denumerable.ofNat_encode]
  exact ⟨by simpa [ltQ_iff] using hq, (ltQ_iff _ _).mpr (lt_min_iff.mp hq').1, hp, hn⟩

end GainSearch

theorem delta_search :
    ∃ r : ℕ × ℕ × ℕ →. QCode, Partrec r ∧
      ∀ a : Expr, a.Everywhere → Continuous a.eval → Inward a.eval →
      ∀ B : ℕ → ℕ, ∃ d, GainData a.eval B d ∧ ∀ i, d i ∈ r (a.code,B 2,i) := by
  classical
  obtain ⟨C⟩ := has_compact
  let search (z : Arg) := Nat.rfind fun n => Part.some (decide (ok C z n))
  have hs : Partrec search :=
    Partrec.rfind (PrimrecPred.computablePred (ok_pr C)).decide.partrec
  refine ⟨_, hs.map (g := fun _ n => cand n) (cand_pr.to_comp.comp Computable.snd).to₂,
    fun a ha hc hiw B => ?_⟩
  have hex (i : ℕ) : ∃ n, n ∈ search (a.code,B 2,i) := by
    obtain ⟨n,hn⟩ := ok_exists C ha hc hiw (B 2) i
    have hdom : (search (a.code,B 2,i)).Dom := Nat.rfind_dom.mpr
      ⟨n, by simp [hn], fun _ => trivial⟩
    exact ⟨_,Part.get_mem hdom⟩
  choose N hN using hex
  refine ⟨fun i => cand (N i), fun i => ?_, fun i => (Part.mem_map_iff _).mpr ⟨N i,hN i,rfl⟩⟩
  have h : ok C (a.code,B 2,i) (N i) := by
    have hspec := Nat.rfind_spec (hN i)
    simpa [eq_comm (a := true)] using hspec
  exact ok_sound C ha h

end Rates
