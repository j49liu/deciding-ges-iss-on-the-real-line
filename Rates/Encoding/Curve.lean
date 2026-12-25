import Rates.Encoding.Penalty
import Rates.Encoding.Label
import Rates.Encoding.Scale

/-! Choosing the curve and preserving a witness label when passing from a
small penalty to an exact zero by the intermediate value theorem. -/

noncomputable section
namespace Rates.Encoding
open Real Set Scalar
variable {m : ℕ} {P : Poly m}

def path (k : Option (Index m) → ℕ) (t : ℝ) : Ambient m :=
  fun i => harmonic (k i) t

structure Model (P : Poly m) where
  p : Data P
  k : Option (Index m) → ℕ
  M : ℕ
  b : ℕ
  hM : 1 ≤ (M:ℝ)
  hit : ∀ e w, residual P e w = 0 →
    ∃ t : ℝ, 1 ≤ t ∧ (e:ℝ) ≤ t ∧ ‖lattice w‖^2 ≤ t ∧
      ‖path k t - lattice w‖ ≤ 1/2 ∧ p.H e (path k t) ≤ 1/2 ∧
      2*t ≤ scale M b e (path k t)

theorem model (P : Poly m) : Nonempty (Model P) := by
  obtain ⟨p⟩ := penalty P
  let ι := Option (Index m)
  let k := fun i => (Fintype.equivFin ι i).val
  have hk : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin ι).injective
  obtain ⟨C,hC,hapo⟩ := approximate_harmonics k hk (Fintype.card ι)
    (fun i => (Fintype.equivFin ι i).isLt)
  obtain ⟨M,b,hM,hscale⟩ := sufficient_scale p.good hC
  refine ⟨⟨p,k,M,b,hM,?_⟩⟩
  intro e w hw
  obtain ⟨T,hT,he,hX,hX₂,h⟩ := hscale e _ (p.target e w hw)
  obtain ⟨t,ht,hy⟩ := hapo (lattice w) T hT hX
  obtain ⟨hd,h₁,h₂⟩ := h _ hy
  exact ⟨t,hT.trans ht.1,he.trans ht.1,hX₂.trans ht.1,hd,h₁,
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans h₂⟩

namespace Model
variable (D : Model P)

def Q (e : ℕ) (t : ℝ) : ℝ :=
  t^2 + (D.p.H e (path D.k t) - 1) * scale D.M D.b e (path D.k t)^2

def N (t : ℝ) : ℝ := label (path D.k t)

theorem restricted : Restricted D.Q :=
  (Restricted.time.pow 2).add (((D.p.good.curve D.k).sub .one).mul
    (((scale_good D.M D.b).curve D.k).pow 2))

theorem label_restricted : Restricted (fun _ => D.N) := label_good.curve D.k

theorem path_even (t : ℝ) : path D.k (-t) = path D.k t :=
  funext fun i => harmonic_even (D.k i) t

theorem even (e : ℕ) (t : ℝ) : D.Q e (-t) = D.Q e t := by
  simp only [Q, D.path_even, neg_sq]

theorem label_even (t : ℝ) : D.N (-t) = D.N t := by simp only [N, D.path_even]

theorem gt_sq (e : ℕ) (t : ℝ) (h : 1 < D.p.H e (path D.k t)) : t^2 < D.Q e t :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h)
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (scale_one D.hM D.b e _))))

theorem small (e : ℕ) (t : ℝ) (ht : |t| ≤ 1) : t^2 < D.Q e t ∧ 1 ≤ D.Q e t := by
  have hz : path D.k t none ≤ 1 := by
    apply le_trans (le_abs_self _)
    unfold path Scalar.harmonic
    rw [abs_mul]
    exact (mul_le_mul ht (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h := D.p.near_zero e _ hz
  refine ⟨D.gt_sq e t (by linarith), ?_⟩
  exact le_add_of_nonneg_of_le (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (scale_one D.hM D.b e _)))

theorem peaks (e : ℕ) (A : ℝ) : ∃ y, A ≤ y ∧ 1 ≤ D.Q e y := by
  obtain ⟨y,hy,he⟩ := harmonic_interpolate (le_max_left 1 A)
    (show |(0:ℝ)| ≤ max 1 A by simp) (D.k none)
  have h := D.p.near_zero e (path D.k y) (he.le.trans zero_le_one)
  exact ⟨y,(le_max_right 1 A).trans hy.1,
    (one_le_pow₀ ((le_max_left 1 A).trans hy.1)).trans (D.gt_sq e y (by linarith)).le⟩

theorem extract (e : ℕ) (t : ℝ) (h : D.Q e t ≤ t^2) :
    ∃ w, residual P e w = 0 ∧ ‖path D.k t - lattice w‖ ≤ 1/2 :=
  D.p.extract e _ (le_of_not_gt (fun hh => (D.gt_sq e t hh).not_ge h))

/-- Apply IVT to the maximum of Q and the signed distance to the box
boundary. Every nonpositive Q lies in a smaller box, so the boundary
cannot account for the zero of the maximum. -/
theorem root (e : ℕ) (w : Index m → ℤ) (hw : residual P e w = 0) :
    ∃ r : ℝ, 1 ≤ r ∧ (e:ℝ) ≤ r ∧ ‖lattice w‖^2 ≤ r ∧ D.Q e r = 0 ∧
      D.N r ≤ 40 * (1 + block w none) := by
  obtain ⟨t,ht,he,hX,hd,hy,hscl⟩ := D.hit e w hw
  let Y := path D.k t
  have hneg : D.Q e t ≤ 0 := by
    have hsq : (2*t)^2 ≤ scale D.M D.b e Y ^ 2 :=
      pow_le_pow_left₀ (by linarith) hscl 2
    have hmul := mul_le_mul_of_nonneg_right
      (show D.p.H e Y - 1 ≤ -(1/2) by change D.p.H e Y ≤ 1/2 at hy; linarith)
      (sq_nonneg (scale D.M D.b e Y))
    change t^2 + (D.p.H e Y - 1) * scale D.M D.b e Y ^ 2 ≤ 0
    nlinarith
  obtain ⟨v,hv,hv₁⟩ := D.peaks e t
  have hc : Continuous (D.Q e) :=
    continuousOn_univ.mp (D.restricted.sineRing.analytic_line e).continuousOn
  have hp : Continuous (path D.k) :=
    continuous_pi fun i => continuous_iff_continuousAt.mpr
      (fun t => (harmonic_analytic (D.k i) t).continuousAt)
  let F := fun s => max (D.Q e s) (‖path D.k s - lattice w‖ - 1)
  have hF : Continuous F := hc.max ((hp.sub continuous_const).norm.sub continuous_const)
  have hft : F t ≤ 0 := max_le hneg (by linarith)
  have hfv : 0 ≤ F v := le_max_of_le_left (by linarith)
  obtain ⟨r,hr,hz⟩ := intermediate_value_Icc hv hF.continuousOn
    (show 0 ∈ Icc (F t) (F v) from ⟨hft,hfv⟩)
  have ⟨h₁,h₂⟩ := max_le_iff.mp (show F r ≤ 0 from hz.le)
  obtain ⟨u,_,hu⟩ := D.extract e r (h₁.trans (sq_nonneg r))
  have heq : u = w := by
    apply separate
    have hh := norm_sub_le_norm_sub_add_norm_sub (lattice u) (path D.k r) (lattice w)
    rw [norm_sub_rev (lattice u) (path D.k r)] at hh
    linarith
  subst u
  refine ⟨r,ht.trans hr.1,he.trans hr.1,hX.trans hr.1,?_,label_upper (by linarith)⟩
  exact (max_choice (D.Q e r) (‖path D.k r - lattice w‖ - 1)).elim
    (fun h => h.symm.trans hz) (fun h => by unfold F at hz; linarith)

end Model
end Rates.Encoding
