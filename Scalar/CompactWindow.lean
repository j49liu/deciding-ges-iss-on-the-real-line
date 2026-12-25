import Scalar.CompactDerivative

/-!
# Reduction of a compact test to simple implicit roots

Closed intervals are covered exactly by a sine-square parametrization.
For a continuous function A on that parameter line, failure of A > 0 is
equivalent to a zero of A(t) (t² + A(0)). The extra factor supplies a
zero if A is everywhere negative. In particular, endpoints and even
orders need no separate tests.
-/

namespace Scalar
open Real Set Nat
namespace Window

noncomputable def lower (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)
noncomputable def upper (u v : ℕ) : ℝ := ((u:ℝ)+1) / ((v:ℝ)+1)

def Ordered (m u v : ℕ) : Prop := v+1 ≤ (u+1)*(m+1)

instance (m u v : ℕ) : Decidable (Ordered m u v) := by unfold Ordered; infer_instance

theorem ordered_iff (m u v : ℕ) :
    Ordered m u v ↔ lower m ≤ upper u v := by
  rw [lower, upper, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  unfold Ordered
  norm_cast

noncomputable def path (l r t : ℝ) := l + (r-l) * (sin t * sin t)

theorem path_range {l r : ℝ} (hl : l ≤ r) : range (path l r) = Icc l r := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have hs : sin t * sin t ≤ 1 := by nlinarith [sq_nonneg (cos t), sin_sq_add_cos_sq t]
    exact ⟨le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hl) (mul_self_nonneg (sin t))),
      by unfold path; nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hl)]⟩
  · intro hx
    have h0 : path l r 0 = l := by simp [path]
    have hπ : path l r (π/2) = r := by simp [path]
    have hc : Continuous (path l r) := by unfold path; fun_prop
    have hv : x ∈ Icc (path l r 0) (path l r (π/2)) := by rwa [h0,hπ]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by positivity) hc.continuousOn hv
    exact ⟨t, ht⟩

/-- Rational constants encoded without a division by zero. -/
def ratio (p q : ℕ) : Expr := .div (.nat p) (.nat (q+1))

theorem ratio_defined (p q : ℕ) (x : ℝ) : (ratio p q).Defined x := by
  exact ⟨trivial, trivial, show ((q+1:ℕ):ℝ) ≠ 0 by positivity⟩

theorem ratio_eval (p q : ℕ) (x : ℝ) : (ratio p q).eval x = (p:ℝ) / (q+1) := by
  simp [ratio,Expr.eval]

def argument (d m u v : ℕ) : Expr :=
  let s := Expr.sin .var
  let l := ratio 1 m
  let r := ratio (u+1) v
  let y := l.add ((r.sub l).mul (s.mul s))
  if d = 0 then y else .sub (.nat 0) y

theorem argument_defined (d m u v : ℕ) (x : ℝ) : (argument d m u v).Defined x := by
  have hl := ratio_defined 1 m x
  have hr := ratio_defined (u+1) v x
  unfold argument
  dsimp only
  split
  · exact ⟨hl,⟨hr,hl⟩,trivial,trivial⟩
  · exact ⟨trivial,hl,⟨hr,hl⟩,trivial,trivial⟩

theorem argument_eval (d m u v : ℕ) (x : ℝ) :
    (argument d m u v).eval x = sidePoint d (path (lower m) (upper u v) x) := by
  by_cases hd : d = 0 <;> simp [argument,sidePoint,hd,Expr.eval,ratio_eval,path,lower,upper]

/-- The desired condition at a point becomes strict positivity. The
literal constant one covers the empty interval. -/
def literal (a : Expr) (k m u v : ℕ) : Expr :=
  if Ordered m u v then
    if k = 0 then .mul a a
    else if k = 1 then .sub (.nat 0) (.mul .var a)
    else .mul .var a
  else .nat 1

def amplitude (a : Expr) (k d m u v : ℕ) : Expr :=
  (literal a k m u v).substitute (argument d m u v)

theorem amplitude_everywhere {a : Expr} (ha : a.Valid) (k d m u v : ℕ) :
    (amplitude a k d m u v).Everywhere := by
  intro x
  apply Expr.defined_substitute (argument_defined d m u v x)
  unfold literal
  by_cases ho : Ordered m u v
  · have hm : path (lower m) (upper u v) x ∈ Icc (lower m) (upper u v) :=
      (path_range ((ordered_iff _ _ _).mp ho)) ▸ mem_range_self x
    have hp : 0 < path (lower m) (upper u v) x :=
      lt_of_lt_of_le (by unfold lower; positivity) hm.1
    have hne : (argument d m u v).eval x ≠ 0 := by
      rw [argument_eval, sidePoint]; split <;> simp [hp.ne']
    have h := ha.1 _ hne
    rw [ite_eq_left ho]
    split
    · exact ⟨h,h⟩
    · split
      · exact ⟨trivial,trivial,h⟩
      · exact ⟨trivial,h⟩
  · rw [ite_eq_right ho]; trivial

theorem amplitude_iff (a : Expr) (k d m u v : ℕ) :
    (∀ x, 0 < (amplitude a k d m u v).eval x) ↔
    ∀ t ∈ Icc (lower m) (upper u v), signTest k a.field (sidePoint d t) := by
  by_cases ho : Ordered m u v
  · rw [← path_range ((ordered_iff _ _ _).mp ho), forall_mem_range]
    apply forall_congr'
    intro x
    have hm : path (lower m) (upper u v) x ∈ Icc (lower m) (upper u v) :=
      (path_range ((ordered_iff _ _ _).mp ho)) ▸ mem_range_self x
    have hp : 0 < path (lower m) (upper u v) x :=
      lt_of_lt_of_le (by unfold lower; positivity) hm.1
    have hne : sidePoint d (path (lower m) (upper u v) x) ≠ 0 := by
      rw [sidePoint]; split <;> simp [hp.ne']
    rw [amplitude, Expr.eval_substitute, argument_eval]
    by_cases hk : k = 0
    · simp [literal, hk, ho, Expr.eval, Expr.field, hne, signTest, ← sq, sq_pos_iff]
    by_cases hk' : k = 1 <;>
      simp [literal,hk,hk',ho,Expr.eval,Expr.field,hne,signTest]
  · have hl := mt (ordered_iff m u v).mpr ho
    simp [amplitude,literal,ho,Expr.eval_substitute,Expr.eval,Icc_eq_empty_of_lt (lt_of_not_ge hl)]

/-- Replacing a positivity test by a zero test. If A has no zero, only
the sign of its value at a single point matters. -/
def detect (a : Expr) : Expr :=
  .mul a (.add (.mul .var .var) (a.substitute (.nat 0)))

theorem detect_eval (a : Expr) (t : ℝ) :
    (detect a).eval t = a.eval t * (t^2 + a.eval 0) := by
  simp [detect, Expr.eval, Expr.eval_substitute, sq]

theorem detect_everywhere {a : Expr} (h : a.Everywhere) : (detect a).Everywhere :=
  fun t => ⟨h t, ⟨trivial,trivial⟩, Expr.defined_substitute (b := .nat 0) (by trivial)
    (h ((Expr.nat 0).eval t))⟩

theorem detect_iff {a : Expr} (ha : a.Everywhere) :
    (¬ ∃ x, (detect a).eval x = 0) ↔ ∀ x, 0 < a.eval x := by
  constructor
  · intro h x
    have h0 : 0 < a.eval 0 := by
      by_contra! hle
      have he := Real.sq_sqrt (neg_nonneg.mpr hle)
      exact h ⟨Real.sqrt (-a.eval 0), by rw [detect_eval, he, neg_add_cancel, mul_zero]⟩
    by_contra! hx
    have hc : Continuous a.eval :=
      continuous_iff_continuousAt.mpr (fun t => (Expr.analyticAt_eval (ha t)).continuousAt)
    obtain ⟨t,-,ht⟩ := isPreconnected_univ.intermediate_value
      (mem_univ x) (mem_univ 0) hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hx,h0.le⟩)
    exact h ⟨t,by rw [detect_eval, ht, zero_mul]⟩
  · rintro h ⟨x, hx⟩
    rw [detect_eval] at hx
    exact (mul_pos (h x) (add_pos_of_nonneg_of_pos (sq_nonneg x) (h 0))).ne' hx

/-- Every compact condition is equivalent to nonvanishing of a formula
defined on all real inputs. -/
theorem encoded (a : Expr) (ha : a.Valid) (k d m u v : ℕ) :
    let F := detect (amplitude a k d m u v)
    F.Everywhere ∧ ((¬∃ x, F.eval x = 0) ↔
      ∀ t ∈ Icc (lower m) (upper u v), signTest k a.field (sidePoint d t)) := by
  have h := amplitude_everywhere ha k d m u v
  exact ⟨detect_everywhere h, (detect_iff h).trans (amplitude_iff a k d m u v)⟩

end Window
end Scalar
