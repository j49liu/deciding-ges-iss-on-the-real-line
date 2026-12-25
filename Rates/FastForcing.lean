import Rates.FastColumn

/-! # Linear gains and the second choice of the phase -/

noncomputable section
namespace Rates
open Real Set

variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}
    {m C e : ℕ} {K B : ℝ}

namespace Fast

theorem linear_lower_bound {x D v c : ℝ} (hc : 4 ≤ c) (hx : 0 ≤ x)
    (h : (1+x^2)*(1-x^2*sin v^(4*2))^2 + c * sin v^2 ≤ D) :
    min x (√x) ≤ x * D := by
  rcases le_total x 1 with hx1 | hx1
  · have h1 : 1 ≤ D :=
      (local_bound (R := 1) (C := c) (by linarith) (by decide) hx hx1).trans h
    exact (min_le_left _ _).trans (le_mul_of_one_le_right hx h1)
  have hc₀ : 0 ≤ c := by linarith
  rcases le_total (x * sin v^4) (1/2) with ht | ht
  · have h1 : 1 ≤ D := by
      refine le_trans ?_ h
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hsq : (x * sin v^4)^2 ≤ (1/2)^2 :=
        (sq_le_sq₀ (by positivity) (by norm_num)).mpr ht
      rw [mul_pow, ← pow_mul] at hsq
      have h1 : 2 ≤ 1+x^2 := by nlinarith
      have h2 : 3/4 ≤ 1-x^2*sin v^(4*2) := by linarith
      calc
        1 ≤ 2*(3/4:ℝ)^2 := by norm_num
        _ ≤ _ := by gcongr
    exact (min_le_left _ _).trans (le_mul_of_one_le_right hx h1)
  have h2 : c * sin v^2 ≤ D := le_trans (le_add_of_nonneg_left (by positivity)) h
  refine (min_le_right _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 hx))
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    x ≤ x * (c^2 * (x*sin v^4)) := by
      apply le_mul_of_one_le_right hx
      calc
        1 ≤ (4:ℝ)^2*(1/2) := by norm_num
        _ ≤ _ := by gcongr
    _ = _ := by ring

theorem linear_lower (hC : 4 ≤ C) (hf : FastFamily (drift Q (fun _ => 1) m C 2) K)
    (e : ℕ) (x V : ℝ) (hV : 0 ≤ V) (hx : 2*V+4*V^2 ≤ |x|) :
    2*V ≤ |drift Q (fun _ => 1) m C 2 e x| := by
  rw [← magnitude_abs (hf.odd e) x, magnitude _ unitLabel _ _ (by decide) hC (abs_nonneg _)]
  refine le_trans ?_ (linear_lower_bound (by exact_mod_cast hC : (4:ℝ) ≤ C) (abs_nonneg x)
    (damping_lower Q unitLabel m C 2 e _))
  exact le_min (by nlinarith) ((Real.le_sqrt (by positivity) (abs_nonneg x)).mpr (by nlinarith))

theorem linear_hit (hB : Nearby U Q N m B) (hC : 4 ≤ C) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ e j n, U e j n →
    ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ |drift Q (fun _ => 1) m C 2 e s| ≤ (A : ℝ)*√s := by
  have hb := hB.nonneg
  obtain ⟨A, hA⟩ := exists_nat_ge (1+B+C)
  have h1 : (1:ℝ) ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) C]
  refine ⟨A, by exact_mod_cast h1, ?_⟩
  intro e j n hu
  obtain ⟨s, hs, hj, hn, hv, hq, -⟩ := hB.hit hu (show 0 < 2 by decide)
  refine ⟨s, hs, hj, hn, ?_⟩
  have hs₀ : 0 ≤ s := by linarith
  have he : s * sin (s^m)^2 = √s := by
    have hsq : (s * sin (s^m)^2)^2 = s := by
      rw [mul_pow, ← pow_mul, sq s, mul_assoc, hv, mul_one]
    exact (sqrt_sq (by positivity : 0 ≤ s * sin (s^m)^2)).symm.trans (congrArg sqrt hsq)
  rw [phase_hit _ unitLabel _ (by decide) hC hs hv, he, mul_one]
  calc
    _ ≤ B * √s + C * √s := add_le_add_left
      (hq.trans (le_mul_of_one_le_right hb (one_le_sqrt.mpr hs))) _
    _ = (B+C) * √s := by ring
    _ ≤ _ := by gcongr; linarith

/-- If a linear sector holds, all the small-force witnesses lie in one
bounded box. This argument also applies after imposing a growth bound. -/
theorem finite_of_hits {g : ℕ → ℝ → ℝ} {A : ℕ} {c : ℝ}
    (hh : ∀ j n, U e j n → ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ |g e s| ≤ (A:ℝ)*√s)
    (hc : 0 < c) (h : Sector (g e) c) : Set.Finite {p : ℕ × ℕ | U e p.1 p.2} := by
  obtain ⟨R, hR⟩ := exists_nat_ge ((c * A)^2)
  refine ((finite_Iic R).prod (finite_Iic R)).subset ?_
  rintro ⟨j,n⟩ hu
  obtain ⟨s, hs, hj, hn, hg⟩ := hh j n hu
  have hs₀ : 0 < s := by linarith
  have hcs : s ≤ c * -g e s := by
    apply (mul_le_mul_iff_right₀ hs₀).mp
    linarith [h s]
  have hb : s ≤ c*A*√s := by
    rw [mul_assoc]
    exact hcs.trans (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hg) hc.le)
  have hroot : √s ≤ c*A := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hs₀)).mp
    rw [← sq, sq_sqrt hs₀.le]
    exact hb
  have hsr : s ≤ R := calc
    s = (√s)^2 := (sq_sqrt hs₀.le).symm
    _ ≤ (c*A)^2 := by gcongr
    _ ≤ _ := hR
  exact ⟨Nat.cast_le.mp (hj.trans hsr), Nat.cast_le.mp (hn.trans hsr)⟩

theorem positive_lower {f : ℝ → ℝ} {R b : ℝ} (h : Continuous f)
    (hp : ∀ x, 0 < f x) (hr : 0 ≤ R) (hb : 0 < b) (htail : ∀ x, R ≤ |x| → b ≤ f x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, t ≤ f x := by
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩) h.continuousOn
  refine ⟨min b (f y), lt_min hb (hp y), ?_⟩
  intro x
  rcases le_total R (|x|) with hx | hx
  · exact (min_le_left _ _).trans (htail x hx)
  · exact (min_le_right _ _).trans (hy (abs_le.mp hx))

theorem sector_of_lower {D : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hb : ∀ x, t ≤ D x) :
    ∃ c : ℝ, 0 < c ∧ Sector (fun x => -x * D x) c := by
  refine ⟨1/t, by positivity, ?_⟩
  intro x
  show x^2 ≤ _
  calc
    _ = 1/t * x^2 * t := by field_simp
    _ ≤ 1/t * x^2 * D x := by gcongr; exact hb x
    _ = _ := by ring

theorem sector_of_finite (h : Encodes U Q N) (hm : Odd m) (hC : 4 ≤ C)
    (hu : Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) :
    ∃ c : ℝ, 0 < c ∧ Sector (drift Q (fun _ => 1) m C 2 e) c := by
  obtain ⟨A, hA⟩ := h.finite e hu
  have hm' : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have hd := damping_restricted h.q unitLabel hm' C 2
  have hd' : Continuous (damping Q (fun _ => 1) m C 2 e) :=
    ((hd.sineRing.analytic_line e).contDiff (n := 1)).continuous
  have ht (x : ℝ) (hx : |A|+1 ≤ |x|) : 1 ≤ damping Q (fun _ => 1) m C 2 e x := by
    have hx1 : 1 ≤ |x| := by linarith [abs_nonneg A]
    have hx2 : |x| ≤ x^2 := by simpa [sq_abs] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 2)
    have hq : 1 ≤ Q e x := by linarith [hA x, le_abs_self A]
    unfold damping
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
    exact one_le_mul_of_one_le_of_one_le (hx1.trans hx2) (one_le_pow₀ hq)
  obtain ⟨t, hp, hb⟩ := positive_lower hd' (damping_pos _ unitLabel _ _ _ (by decide) hC)
    (by positivity) one_pos ht
  exact sector_of_lower hp hb

end Fast

/-- The second family and the nonlinear gain certificate. -/
theorem Encodes.linear_family (h : Encodes U Q N) (hK : 1 < K) :
    ∃ g : ℕ → ℝ → ℝ, FastFamily g K ∧
    (∀ e x V, 0 ≤ V → 2*V+4*V^2 ≤ |x| → 2*V ≤ |g e x|) ∧
    (∀ e, (∃ c : ℝ, 0 < c ∧ Sector (g e) c) ↔ Set.Finite {p : ℕ × ℕ | U e p.1 p.2}) ∧
    ∃ A : ℕ, 1 ≤ A ∧ ∀ e j n, U e j n →
      ∃ s : ℝ, 1 ≤ s ∧ j ≤ s ∧ n ≤ s ∧ |g e s| ≤ (A:ℝ)*√s := by
  obtain ⟨m, B, hB⟩ := Fast.nearby h
  obtain ⟨C, hC, hfamily⟩ := Fast.families h hB.odd hK
  have hf := hfamily Fast.unitLabel (show 0 < 2 by decide)
  have hhit := Fast.linear_hit hB hC
  refine ⟨_, hf, Fast.linear_lower hC hf, ?_, hhit⟩
  obtain ⟨A, -, ha⟩ := hhit
  intro e
  exact ⟨fun ⟨_,hc,hs⟩ => Fast.finite_of_hits (ha e) hc hs,
    Fast.sector_of_finite h hB.odd hC⟩

end Rates
