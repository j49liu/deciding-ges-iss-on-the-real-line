import Rates.Encoding.Curve
import Rates.Encoding.Search

/-! A partial recursive program returning one integer scale bound per accepted
pair, valid on the entire union of its witness boxes. -/

noncomputable section
namespace Rates.Encoding
variable {m : ℕ} {P : Poly m} {U : ℕ → ℕ → ℕ → Prop}
open Real

def radius (j n : ℕ) (w : Fin m → ℕ) : ℕ := 1 + 4 * (1 + j + n + ∑ i, w i)

def cap (M b : ℕ) (x : Triple) (w : Fin m → ℕ) : ℕ :=
  M * (1 + x.1 + Fintype.card (Option (Index m)) * radius x.2.1 x.2.2 w ^ 2)^b

private theorem sum_prim (s : Finset (Fin m)) :
    Primrec fun a : Query m => ∑ i ∈ s, a.2 i := by
  induction s using Finset.induction with
  | empty => simpa using Primrec.const (α := Query m) (0:ℕ)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, id] using!
      Primrec.nat_add.comp (Primrec.fin_app.comp Primrec.snd (.const i)) ih

private theorem pow_prim {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun a => f a ^ k := by
  induction k with
  | zero => simpa using Primrec.const (α := α) (1:ℕ)
  | succ k ih => simpa only [pow_succ] using Primrec.nat_mul.comp ih hf

theorem cap_prim (M b : ℕ) : Primrec₂ (cap (m := m) M b) := by
  have hr : Primrec fun a : Query m => radius a.1.2.1 a.1.2.2 a.2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (.const 4)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 1)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (sum_prim Finset.univ)))
  exact Primrec.nat_mul.comp (.const M) (pow_prim (Primrec.nat_add.comp
    (Primrec.nat_add.comp (.const 1) (Primrec.fst.comp Primrec.fst))
    (Primrec.nat_mul.comp (.const _) (pow_prim hr 2))) b)

def bound (P : Poly m) (M b : ℕ) (x : Triple) : Part ℕ :=
  (findWitness P x).map (cap M b x)

theorem bound_partrec (P : Poly m) (M b : ℕ) : Partrec (bound P M b) :=
  (witness_partrec P).map (cap_prim M b).to_comp

theorem bound_dom (hP : Represents P U) (M b e j n : ℕ) (h : U e j n) :
    (bound P M b (e,j,n)).Dom := by
  obtain ⟨w,hw⟩ := (hP e j n).1.mp h
  exact (witness_found hP hw).choose

def aux (k : Index m → ℤ) (i : Fin m) : ℕ := block k (some (some i))

private theorem radius_le (k : Index m → ℤ) {X : Ambient m} (hX : ‖X - lattice k‖ ≤ 1)
    (i : Option (Index m)) :
    |X i| ≤ radius (block k none) (block k (some none)) (aux k) := by
  let A := 1 + block k none + block k (some none) + ∑ i, aux k i
  have ha : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega)
  have hb (s : Slot m) : block k s ≤ A := by
    dsimp [A]
    rcases s with _|_|j
    · omega
    · omega
    · have h : block k (some (some j)) ≤ ∑ i, aux k i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (aux k i)) (Finset.mem_univ j)
      omega
  have hl : |lattice k i| ≤ 4 * (A:ℝ) := by
    rcases i with _|⟨s,a⟩
    · rw [lattice,abs_of_pos pi_pos]
      linarith [pi_le_four]
    · rw [lattice,abs_mul,abs_of_pos pi_pos]
      apply mul_le_mul pi_le_four _ (abs_nonneg _) (by norm_num)
      have hh : (k (s,a)).natAbs^2 ≤ block k s :=
        Finset.single_le_sum (fun t _ => Nat.zero_le ((k (s,t)).natAbs ^ 2)) (Finset.mem_univ a)
      have ht : (k (s,a)).natAbs ≤ A := by nlinarith [hb s]
      simpa using (show ((k (s,a)).natAbs : ℝ) ≤ A by exact_mod_cast ht)
  have hg := (norm_le_pi_norm (X - lattice k) i).trans hX
  rw [Real.norm_eq_abs,Pi.sub_apply] at hg
  change |X i| ≤ ((1 + 4 * A : ℕ) : ℝ)
  push_cast
  linarith [abs_sub_abs_le_abs_sub (X i) (lattice k i)]

theorem cap_le (M b e : ℕ) (k : Index m → ℤ) {X : Ambient m}
    (hX : ‖X - lattice k‖ ≤ 1) :
    scale M b e X ≤ cap M b (e,block k none,block k (some none)) (aux k) := by
  let R := radius (block k none) (block k (some none)) (aux k)
  have hx : ∑ i, X i ^ 2 ≤ ∑ _i : Option (Index m), (R:ℝ)^2 := by
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_sq' (abs_le.mp (radius_le k hX i)).1 (abs_le.mp (radius_le k hX i)).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx
  dsimp [cap,scale]
  push_cast
  gcongr

theorem Model.recover (D : Model P) (hP : Represents P U) (e : ℕ) (x : ℝ)
    (h : D.Q e x < x^2) :
    ∃ j n m, U e j n ∧ m ∈ bound P D.M D.b (e,j,n) ∧
      j ≤ 4 * D.N x ∧ x^2 ≤ D.Q e x + (m:ℝ)^2 := by
  obtain ⟨k,hk,hd⟩ := D.extract e x h.le
  let Y := path D.k x
  let j := block k none
  let n := block k (some none)
  have hw : val P e j n (aux k) = 0 := hk
  have hh : ‖Y - lattice k‖ ≤ 1 := hd.trans (by norm_num)
  refine ⟨j,n,_,(hP e j n).1.mpr ⟨_,hw⟩,Part.mem_map _ (witness_found hP hw),label_lower hh,?_⟩
  have hs := pow_le_pow_left₀ (show 0 ≤ scale D.M D.b e Y from
    zero_le_one.trans (scale_one D.hM _ _ _)) (cap_le D.M D.b e k hh) 2
  change x^2 ≤ x^2 + (D.p.H e Y - 1) * scale D.M D.b e Y^2 +
    (cap D.M D.b (e,j,n) (aux k):ℝ)^2
  linarith [mul_nonneg (D.p.nonneg e Y) (sq_nonneg (scale D.M D.b e Y))]

end Rates.Encoding
