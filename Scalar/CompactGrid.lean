import Scalar.CompactBracket

/-!
# Certifying positivity by a rational mesh

The fixed parameter interval [0,2] maps onto every rational closed interval
by the sine parametrization. If meshes at all resolutions fail, a subsequence
of failed cells shrinks to a point contradicting convergence of the enclosure.
-/

namespace Scalar.Grid

open Filter Set Numeric
open scoped Topology

def cell (i n : ℕ) : Box := ((i,0,n),(1,0,n),true)
def width (n : ℕ) : ℕ := 2 * (n+1) + 1
def Pass (g n : ℕ) : Prop := ∀ i < width n, (enclose g (cell i n) n).pos

theorem pass_pr : PrimrecRel Pass := by
  let T (i z : ℕ) := (enclose z.unpair.1 (cell i z.unpair.2) z.unpair.2).pos
  have hp : Primrec (fun p : ℕ × ℕ => p.2.unpair) := Primrec.unpair.comp .snd
  have hn := Primrec.snd.comp hp
  have hc : Primrec (fun p : ℕ × ℕ => cell p.1 p.2.unpair.2) :=
    (Primrec.fst.pair ((Primrec.const 0).pair hn)).pair
      (((Primrec.const 1).pair ((Primrec.const 0).pair hn)).pair (.const true))
  have he : Primrec (fun p : ℕ × ℕ => enclose p.2.unpair.1 (cell p.1 p.2.unpair.2) p.2.unpair.2) :=
    (enclose_pr.comp ((Primrec.fst.comp hp).pair (hc.pair hn))).of_eq fun _ => rfl
  have ht : PrimrecRel T := Box.pos_pr.comp he
  have hw : Primrec width := Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) Primrec.succ)
  change PrimrecPred (fun p : ℕ × ℕ => Pass p.1 p.2)
  apply (ht.forall_lt.comp (hw.comp .snd) (Primrec₂.natPair.comp .fst .snd)).of_eq
  intro p
  simp [T,Pass]

theorem cell_center (i n : ℕ) : val (cell i n).1 = (i:ℝ) / (n+1 : ℝ) := by
  simp [val,cell]

theorem cell_radius (i n : ℕ) : val (cell i n).2.1 = 1 / (n+1 : ℝ) := by
  simp [val,cell]

theorem cover {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) (n : ℕ) :
    ∃ i < width n, (cell i n).Contains x := by
  let i := ⌊x * (n+1 : ℝ)⌋₊
  have hi : (i:ℝ) ≤ x * (n+1 : ℝ) := Nat.floor_le (mul_nonneg hx.1 (by positivity))
  have hu : x * (n+1 : ℝ) < (i:ℝ) + 1 := Nat.lt_floor_add_one _
  have hm := hi.trans (mul_le_mul_of_nonneg_right hx.2 (by positivity))
  refine ⟨i, Nat.lt_succ_of_le (by exact_mod_cast hm), ?_⟩
  rw [Box.Contains,cell_center,cell_radius,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ (by positivity)).mpr hi))]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith

theorem sound {g : Expr} {n : ℕ} (h : Pass g.code n) :
    ∀ x ∈ Icc (0:ℝ) 2, 0 < g.eval x := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := cover hx n
  exact (enclosure_sound g (n := n) hx (h i hi).1).2.positive (h i hi)

theorem complete {g : Expr} (hg : g.Everywhere) (h : ∀ x ∈ Icc (0:ℝ) 2, 0 < g.eval x) :
    ∃ n, Pass g.code n := by
  by_contra! hn
  unfold Pass at hn
  push Not at hn
  choose i hi he using hn
  have hx (n : ℕ) : val (cell (i n) n).1 ∈ Icc (0:ℝ) 2 := by
    rw [cell_center]
    have hb : i n ≤ 2 * (n+1) := Nat.le_of_lt_succ (hi n)
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hb)⟩
  obtain ⟨x,hx,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  have hc : Box.Converges (fun j => cell (i (φ j)) (φ j)) atTop x := by
    refine ⟨ht,?_,.of_forall fun _ => rfl⟩
    simp only [cell_radius]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨j,hj⟩ := ((enclosure_converges hc hφ.tendsto_atTop (hg x)).positive (h x hx)).exists
  exact he (φ j) hj

end Scalar.Grid
