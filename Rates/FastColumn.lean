import Rates.FastFields

/-! # Detecting infinite columns by small forces -/

noncomputable section
namespace Rates
open Real Set

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}
    {m C e : ℕ} {K B : ℝ}

namespace Fast

theorem column_hit (h : Encodes U Q N) (hB : Nearby U Q N m B) (hC : 4 ≤ C) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ e j n, U e j n →
    ∃ s : ℝ, n ≤ s ∧ |drift Q N m C 1 e s| ≤ (A : ℝ)*(1+j) := by
  have hb := hB.nonneg
  obtain ⟨A, hA⟩ := exists_nat_ge (1 + B + C*(40+B))
  have h1 : (1:ℝ) ≤ A := by linarith [show 0 ≤ (C:ℝ)*(40+B) by positivity]
  refine ⟨A, by exact_mod_cast h1, ?_⟩
  intro e j n hu
  obtain ⟨s, hs, -, hn, hv, hq, hl⟩ := hB.hit hu (show 0 < 1 by decide)
  refine ⟨s, hn, ?_⟩
  rw [phase_hit _ (columnLabel h) _ (by decide) hC hs hv]
  change s * sin (s^m)^2 = 1 at hv
  rw [hv, mul_one]
  calc
    _ ≤ B + C*(40*(1+(j:ℝ)) + B) := by gcongr
    _ ≤ (1 + B + C*(40+B)) * (1+j) := by
      have : 0 ≤ (B + C*B)*j := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) j]
    _ ≤ _ := by gcongr

private theorem small {x q v l c M : ℝ}
    (hc : 4 ≤ c) (hl : 1 ≤ l) (hM : 0 ≤ M) (hx : 8*(M+1) ≤ x)
    (hs : x * (x^2*q^2 + (1+x^2)*(1-x^2*v^4)^2 + c*l*v^2) < 2*M) :
    q < 1 ∧ l ≤ 2*M := by
  have hx1 : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < l := by linarith
  have hc₀ : 0 < c := by linarith
  have h' : x^2*q^2 + (1+x^2)*(1-x^2*v^4)^2 + c*l*v^2 < 1/4 :=
    lt_of_mul_lt_mul_left (hs.trans (show 2*M < x * (1/4) by linarith)) hx₀.le
  have hq := sq_nonneg q
  have hw := sq_nonneg (1-x^2*v^4)
  have hj : q^2 + (1-x^2*v^4)^2 < 1/4 := by
    refine lt_of_le_of_lt ?_ h'
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact add_le_add (le_mul_of_one_le_left hq (one_le_pow₀ hx1))
      (le_mul_of_one_le_left hw (le_add_of_nonneg_right (sq_nonneg _)))
  refine ⟨by nlinarith, ?_⟩
  have hv : 1/2 ≤ x*v^2 := by
    have hsq : (1-(x*v^2)^2)^2 < 1/4 := by
      rw [mul_pow, ← pow_mul]
      norm_num
      linarith
    have hv₀ : 0 ≤ x*v^2 := by positivity
    by_contra! hv
    have : (x*v^2)^2 ≤ 1/4 := by nlinarith
    nlinarith [sq_nonneg (1-(x*v^2)^2 - 3/4)]
  have hlast : x * (c*l*v^2) < 2*M :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hx₀.le) hs
  have hlow : 4*l * (1/2) ≤ c*l*(x*v^2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc hl₀.le) hv (by norm_num) (by positivity)
  linarith

theorem column_recover (h : Encodes U Q N) (hC : 4 ≤ C)
    {g : ℕ → ℝ → ℝ}
    (hsmall : ∀ e (M : ℕ) x, |g e x| < M → 8*((M:ℝ)+1) ≤ |x| →
      |drift Q N m C 1 e (|x|)| < 2*M) :
    ∃ b : ℕ × ℕ × ℕ →. ℕ, Partrec b ∧
    (∀ e j n, U e j n → (b (e,j,n)).Dom) ∧
    ∀ e (M : ℕ) x, |g e x| < M → 8*((M:ℝ)+1) ≤ |x| →
      ∃ j n p, U e j n ∧ p ∈ b (e,j,n) ∧ j ≤ 8*M ∧ |x| ≤ (p:ℝ)+1 := by
  obtain ⟨b, hb, hd, hrec⟩ := h.recover
  refine ⟨b, hb, hd, ?_⟩
  intro e M x hx hx'
  replace hx := hsmall e M x hx hx'
  rw [magnitude _ (columnLabel h) _ _ (by decide) hC
      (abs_nonneg _)] at hx
  have hc : (4:ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨hq, hl⟩ := small (q := Q e (|x|)) (v := sin (|x|^m))
    hc (h.one_le _) (Nat.cast_nonneg M) hx' hx
  have hx1 : 1 ≤ |x| := by linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨j,n,p,hu,hp,hj,hs⟩ := hrec e _ (hq.trans_le (one_le_pow₀ hx1))
  refine ⟨j,n,p,hu,hp,?_,?_⟩
  · have : (j:ℝ) ≤ 8*M := by linarith
    exact_mod_cast this
  · nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem all_finite {g : ℝ → ℝ} {A : ℕ} (hg : ProperForce g)
    (h : ∀ j n, U e j n → ∃ s : ℝ, n ≤ s ∧ |g s| ≤ (A : ℝ)*(1+j)) :
    ∀ j, Set.Finite {n | U e j n} := by
  intro j
  obtain ⟨R, hR⟩ := hg (A*(1+j)+1)
  refine (finite_Iic R).subset ?_
  intro n hn
  obtain ⟨s, hns, hs⟩ := h j n hn
  change n ≤ R
  by_contra! hnr
  have hfar : (R:ℝ) ≤ |s| :=
    (Nat.cast_le.mpr hnr.le).trans (hns.trans (le_abs_self _))
  have hbad := hR s hfar
  push_cast at hbad
  linarith

theorem proper {g : ℝ → ℝ} {b : ℕ × ℕ × ℕ →. ℕ}
    (h : ∀ (M : ℕ) x, |g x| < M → 8*((M:ℝ)+1) ≤ |x| →
      ∃ j n p, U e j n ∧ p ∈ b (e,j,n) ∧ j ≤ 8*M ∧ |x| ≤ (p:ℝ)+1)
    (hf : ∀ j, Set.Finite {n | U e j n}) : ProperForce g := by
  intro M
  let S (j n : ℕ) := {p | p ∈ b (e,j,n)}
  have hs (j n : ℕ) : (S j n).Finite :=
    Set.Subsingleton.finite (fun _ hp _ hq => Part.mem_unique hp hq)
  have hfin : (⋃ j ∈ Iic (8*M), ⋃ n ∈ {n | U e j n}, S j n).Finite :=
    (finite_Iic _).biUnion (fun j _ => (hf j).biUnion (fun n _ => hs j n))
  obtain ⟨R,hR⟩ := hfin.bddAbove
  refine ⟨8*(M+1) + R+2, ?_⟩
  intro x hx
  push_cast at hx
  by_contra! hbad
  obtain ⟨j,n,p,hu,hp,hj,hs⟩ :=
    h M x hbad (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hpr : p ≤ R := hR (mem_biUnion hj (mem_biUnion (show n ∈ {n | U e j n} from hu) hp))
  linarith [Nat.cast_le (α := ℝ) |>.mpr hpr, Nat.cast_nonneg (α := ℝ) M]

end Fast

/-- Lemma 5.2. -/
theorem Encodes.column_family (h : Encodes U Q N) (hK : 1 < K) :
    ∃ g : ℕ → ℝ → ℝ, FastFamily g K ∧ ColumnEvidence U g := by
  obtain ⟨m, B, hB⟩ := Fast.nearby h
  obtain ⟨C, hC, hfamily⟩ := Fast.families h hB.odd hK
  have hf := hfamily (Fast.columnLabel h) (show 0 < 1 by decide)
  have hhit := Fast.column_hit h hB hC
  have hrec := Fast.column_recover (m := m) (g := Fast.drift Q N m C 1) h hC
    (fun e M x hx _ => by rw [Fast.magnitude_abs (hf.odd e) x]; linarith [abs_nonneg (Fast.drift Q N m C 1 e x)])
  refine ⟨_, hf, ?_, hhit, hrec⟩
  obtain ⟨A, -, ha⟩ := hhit
  obtain ⟨b, -, -, hb⟩ := hrec
  intro e
  exact ⟨fun hg => Fast.all_finite hg (ha e), Fast.proper (hb e)⟩

end Rates
