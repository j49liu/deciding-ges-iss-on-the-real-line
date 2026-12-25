import Scalar.AnalyticBasic
import Scalar.AnalyticCode
import Scalar.BasinUpper

/-!
# Derivative expressions and simple implicit definitions

Every zero of a nontrivial real analytic expression, regular on the
whole real line, is a simple zero of one of its derivative expressions.
The compiler preserves the prescribed domain at every input point.
-/

namespace Scalar.Expr

open Real Nat Set

/-- Cosine in the original grammar. -/
def cosTerm (a : Expr) : Expr :=
  let b := sin (div a (nat 2))
  sub (nat 1) (mul (nat 2) (mul b b))

theorem cosTerm_eval (a : Expr) (x : ℝ) : a.cosTerm.eval x = Real.cos (a.eval x) := by
  simp only [cosTerm, eval, Nat.cast_one, Nat.cast_ofNat]
  have ht := Real.cos_two_mul' (a.eval x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  linarith [Real.sin_sq_add_cos_sq (a.eval x/2)]

theorem cosTerm_defined {a : Expr} {x : ℝ} (hx : a.Defined x) : a.cosTerm.Defined x := by
  simp [cosTerm, Defined, eval, hx]

def diff : Expr → Expr
  | nat _ => nat 0
  | var => nat 1
  | add a b => add a.diff b.diff
  | sub a b => sub a.diff b.diff
  | mul a b => add (mul a.diff b) (mul a b.diff)
  | div a b => div (sub (mul a.diff b) (mul a b.diff)) (mul b b)
  | sin a => mul a.cosTerm a.diff
  | exp a => mul (exp a) a.diff

theorem diff_defined {a : Expr} {x : ℝ} (hx : a.Defined x) : a.diff.Defined x := by
  induction a with
  | nat | var => trivial
  | add _ _ ha hb | sub _ _ ha hb => exact ⟨ha hx.1, hb hx.2⟩
  | mul _ _ ha hb => exact ⟨⟨ha hx.1,hx.2⟩,⟨hx.1,hb hx.2⟩⟩
  | div _ _ ha hb =>
    exact ⟨⟨⟨ha hx.1,hx.2.1⟩,⟨hx.1,hb hx.2.1⟩⟩,⟨hx.2.1,hx.2.1⟩,mul_ne_zero hx.2.2 hx.2.2⟩
  | sin _ ha => exact ⟨cosTerm_defined hx,ha hx⟩
  | exp _ ha => exact ⟨hx,ha hx⟩

theorem diff_correct {a : Expr} {x : ℝ} (hx : a.Defined x) :
    HasDerivAt a.eval (a.diff.eval x) x := by
  induction a with
  | nat n => simpa [diff,eval] using hasDerivAt_const x (n:ℝ)
  | var => simpa [diff,eval] using hasDerivAt_id' x
  | add _ _ ha hb => exact (ha hx.1).add (hb hx.2)
  | sub _ _ ha hb => exact (ha hx.1).sub (hb hx.2)
  | mul _ _ ha hb => exact (ha hx.1).mul (hb hx.2)
  | div a b ha hb =>
    have h := (ha hx.1).div (hb hx.2.1) hx.2.2
    rw [sq] at h
    exact h
  | sin a ha =>
    rw [diff, eval, cosTerm_eval]
    exact (ha hx).sin
  | exp a ha => exact (ha hx).exp

def Everywhere (a : Expr) : Prop := ∀ x, a.Defined x

theorem Everywhere.diff {a : Expr} (h : a.Everywhere) : a.diff.Everywhere :=
  fun x => diff_defined (h x)

theorem Everywhere.derivative {a : Expr} (h : a.Everywhere) :
    deriv a.eval = a.diff.eval := funext fun x => (diff_correct (h x)).deriv

/-- For a vanishing germ we use the equation x = 0. Otherwise some
derivative has a simple zero at the original root. -/
def defining (a : Expr) : ℕ → Expr
  | 0 => var
  | k+1 => (diff^[k]) a

theorem Everywhere.defining {a : Expr} (h : a.Everywhere) (n : ℕ) :
    (a.defining n).Everywhere := by
  cases n with
  | zero => intro x; trivial
  | succ n =>
    simp only [Expr.defining]
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.diff

theorem Everywhere.simple_of_order {a : Expr} {x : ℝ} (ha : a.Everywhere) {n : ℕ}
    (ho : analyticOrderAt a.eval x = (n:ℕ∞) + 1) :
    ((Expr.diff^[n]) a).eval x = 0 ∧ deriv ((Expr.diff^[n]) a).eval x ≠ 0 := by
  induction n generalizing a with
  | zero =>
    have hf := analyticAt_eval (ha x)
    have hz := hf.analyticOrderAt_ne_zero.mp (by rw [ho]; simp)
    refine ⟨hz, hf.deriv.analyticOrderAt_eq_zero.mp ?_⟩
    exact (analyticOrderAt_deriv_eq_iff hf hz).mp ho
  | succ n ih =>
    have hf := analyticAt_eval (ha x)
    have hz := hf.analyticOrderAt_ne_zero.mp (by rw [ho]; simp)
    rw [Function.iterate_succ_apply]
    apply ih ha.diff
    rw [← ha.derivative, ← Nat.cast_add_one]
    exact (analyticOrderAt_deriv_eq_iff hf hz).mp ho

theorem Everywhere.exists_simple {a : Expr} (ha : a.Everywhere) {x : ℝ} (hx : a.eval x = 0) :
    ∃ (n : ℕ) (t : ℝ), (a.defining n).eval t = 0 ∧
      deriv (a.defining n).eval t ≠ 0 ∧ a.eval t = 0 := by
  by_cases ho : analyticOrderAt a.eval x = ⊤
  · have hf : AnalyticOnNhd ℝ a.eval univ := fun t _ => analyticAt_eval (ha t)
    have heq : a.eval = fun _ => 0 := hf.eq_of_eventuallyEq
      (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ho)
    exact ⟨0, 0, rfl, (hasDerivAt_id' (0:ℝ)).deriv.trans_ne one_ne_zero, congrFun heq 0⟩
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ho
  cases n with
  | zero => exact ((analyticAt_eval (ha x)).analyticOrderAt_ne_zero.mpr hx
      (by simpa using hn.symm)).elim
  | succ n =>
    obtain ⟨hz,hd⟩ := ha.simple_of_order (n := n) (x := x) (by simpa using hn.symm)
    exact ⟨n+1,x,hz,hd,hx⟩

namespace Compiler

def bin (i x y : ℕ) := pair i (pair x y)

theorem bin_pr (i : ℕ) : Primrec₂ (bin i) :=
  (Primrec₂.natPair.comp (.const i) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem tag_pr (i : ℕ) : Primrec (pair i) := Primrec₂.natPair.comp (.const i) .id

def cosCode (x : ℕ) : ℕ :=
  let y := pair 6 (bin 5 x (nat 2).code)
  bin 3 (nat 1).code (bin 4 (nat 2).code (bin 4 y y))

theorem cos_pr : Primrec cosCode := by
  have h := (tag_pr 6).comp ((bin_pr 5).comp .id (.const (nat 2).code))
  exact (bin_pr 3).comp (.const _) ((bin_pr 4).comp (.const _) ((bin_pr 4).comp h h))

private def diffOps : Ops (ℕ × ℕ) :=
  ⟨fun k => ((nat k).code, (nat 0).code),
    (var.code,(nat 1).code),
    fun a b => (bin 2 a.1 b.1, bin 2 a.2 b.2),
    fun a b => (bin 3 a.1 b.1, bin 3 a.2 b.2),
    fun a b => (bin 4 a.1 b.1, bin 2 (bin 4 a.2 b.1) (bin 4 a.1 b.2)),
    fun a b => (bin 5 a.1 b.1, bin 5 (bin 3 (bin 4 a.2 b.1) (bin 4 a.1 b.2)) (bin 4 b.1 b.1)),
    fun a => (pair 6 a.1,bin 4 (cosCode a.1) a.2),
    fun a => (pair 7 a.1,bin 4 (pair 7 a.1) a.2)⟩

private theorem diff_effective : diffOps.Effective := by
  let σ := (ℕ × ℕ) × (ℕ × ℕ)
  have a : Primrec (fun x : σ => x.1.1) := Primrec.fst.comp .fst
  have b : Primrec (fun x : σ => x.2.1) := Primrec.fst.comp .snd
  have a' : Primrec (fun x : σ => x.1.2) := Primrec.snd.comp .fst
  have b' : Primrec (fun x : σ => x.2.2) := Primrec.snd.comp .snd
  have ab := (bin_pr 4).comp a' b
  have ba := (bin_pr 4).comp a b'
  exact ⟨(tag_pr 0).pair (.const _),
    (((bin_pr 2).comp a b).pair ((bin_pr 2).comp a' b')).to₂,
    (((bin_pr 3).comp a b).pair ((bin_pr 3).comp a' b')).to₂,
    (((bin_pr 4).comp a b).pair ((bin_pr 2).comp ab ba)).to₂,
    (((bin_pr 5).comp a b).pair ((bin_pr 5).comp ((bin_pr 3).comp ab ba)
      ((bin_pr 4).comp b b))).to₂,
    ((tag_pr 6).comp .fst).pair ((bin_pr 4).comp (cos_pr.comp .fst) .snd),
    ((tag_pr 7).comp .fst).pair ((bin_pr 4).comp ((tag_pr 7).comp .fst) .snd)⟩

def diffCode (x : ℕ) : ℕ := (diffOps.run x).2

theorem diffCode_pr : Primrec diffCode := Primrec.snd.comp (Ops.run_primrec diff_effective)

theorem diffCode_spec (a : Expr) : diffCode a.code = a.diff.code := by
  have h : fold diffOps a = (a.code,a.diff.code) := by
    induction a <;> simp only [fold, *] <;> rfl
  rw [diffCode, Ops.run_code, h]

def definingCode (x n : ℕ) : ℕ := Nat.casesOn n var.code (fun k => (diffCode^[k]) x)

theorem definingCode_pr : Primrec₂ definingCode := by
  have h : Primrec₂ fun x k => (diffCode^[k]) x := by
    let g := fun (_ : ℕ) (p : ℕ × ℕ) => diffCode p.2
    have hg : Primrec₂ g := (diffCode_pr.comp (Primrec.snd.comp .snd)).to₂
    apply (Primrec.nat_rec (f := id) Primrec.id hg).of_eq
    intro x k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact congrArg diffCode ih
  change Primrec (fun p : ℕ × ℕ => definingCode p.1 p.2)
  apply (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0))
    (.const var.code) (h.comp .fst (Primrec.pred.comp .snd))).of_eq
  rintro ⟨x, _ | k⟩ <;> rfl

theorem definingCode_spec (a : Expr) (n : ℕ) :
    definingCode a.code n = (a.defining n).code := by
  cases n with
  | zero => rfl
  | succ k =>
    change (diffCode^[k]) a.code = ((diff^[k]) a).code
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, diffCode_spec]

end Compiler
end Scalar.Expr
