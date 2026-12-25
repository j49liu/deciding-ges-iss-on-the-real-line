import Scalar.Syntax

/-!
# Primitive recursion on encoded elementary expressions

Compile a structural fold to a total primitive recursive map of natural
numbers. At step n we have a table of results for every smaller code,
including the operands of every valid compound expression of code n.
No validity assumption on an arbitrary natural input is needed.
-/

namespace Scalar.Expr

open Nat

variable {σ : Type} [Primcodable σ] [Inhabited σ]

/-- Data for structural recursion on expressions. -/
structure Ops (σ : Type) where
  num : ℕ → σ
  arg : σ
  add : σ → σ → σ
  sub : σ → σ → σ
  mul : σ → σ → σ
  div : σ → σ → σ
  sin : σ → σ
  exp : σ → σ

def fold (o : Ops σ) : Expr → σ
  | .nat n => o.num n
  | .var => o.arg
  | .add a b => o.add (fold o a) (fold o b)
  | .sub a b => o.sub (fold o a) (fold o b)
  | .mul a b => o.mul (fold o a) (fold o b)
  | .div a b => o.div (fold o a) (fold o b)
  | .sin a => o.sin (fold o a)
  | .exp a => o.exp (fold o a)

structure Ops.Effective (o : Ops σ) : Prop where
  num : Primrec o.num
  add : Primrec₂ o.add
  sub : Primrec₂ o.sub
  mul : Primrec₂ o.mul
  div : Primrec₂ o.div
  sin : Primrec o.sin
  exp : Primrec o.exp

namespace Ops

private def step (o : Ops σ) (l : List σ) : σ :=
  let c := l.length.unpair
  let p := c.2.unpair
  let i := c.1
  let u := l[c.2]?.getD default
  let v := l[p.1]?.getD default
  let w := l[p.2]?.getD default
  if i = 0 then o.num c.2 else
  if i = 1 then o.arg else
  if i = 2 then o.add v w else
  if i = 3 then o.sub v w else
  if i = 4 then o.mul v w else
  if i = 5 then o.div v w else
  if i = 6 then o.sin u else o.exp u

def table (o : Ops σ) (n : ℕ) : List σ :=
  Nat.rec [] (fun _ l ↦ l ++ [o.step l]) n

def run (o : Ops σ) (n : ℕ) : σ := o.step (o.table n)

omit [Primcodable σ] in
private theorem table_eq (o : Ops σ) (n : ℕ) : o.table n = (List.range n).map o.run := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    rfl

private theorem child_lt {i : ℕ} (hi : 0 < i) (a : ℕ) : a < pair i a :=
  lt_of_le_of_lt (right_le_pair 0 a) (pair_lt_pair_left _ hi)

omit [Primcodable σ] in
private theorem unary {i : ℕ} (hi : 0 < i) (o : Ops σ) (a : ℕ) :
    ((List.range (pair i a)).map o.run)[a]?.getD default = o.run a := by
  simp [List.getElem?_range (child_lt hi a)]

omit [Primcodable σ] in
private theorem left {i : ℕ} (hi : 0 < i) (o : Ops σ) (a b : ℕ) :
    ((List.range (pair i (pair a b))).map o.run)[a]?.getD default = o.run a := by
  simp [List.getElem?_range ((left_le_pair a b).trans_lt (child_lt hi _))]

omit [Primcodable σ] in
private theorem right {i : ℕ} (hi : 0 < i) (o : Ops σ) (a b : ℕ) :
    ((List.range (pair i (pair a b))).map o.run)[b]?.getD default = o.run b := by
  simp [List.getElem?_range ((right_le_pair a b).trans_lt (child_lt hi _))]

omit [Primcodable σ] in
theorem run_code (o : Ops σ) (a : Expr) : o.run a.code = fold o a := by
  induction a <;> rw [run, table_eq] <;>
    simp only [step, code, fold, List.length_map, List.length_range, Nat.unpair_pair]
  all_goals norm_num only [ite_true, ite_false]
  all_goals simp (disch := decide) only [left, right, unary, *]

variable {o : Ops σ} {α : Type} [Primcodable α]

/-- A fold may also use parameters, such as the order of a Taylor truncation. -/
structure Uniform (O : α → Ops σ) : Prop where
  num : Primrec₂ fun p i ↦ (O p).num i
  arg : Primrec fun p ↦ (O p).arg
  add : Primrec fun z : α × σ × σ ↦ (O z.1).add z.2.1 z.2.2
  sub : Primrec fun z : α × σ × σ ↦ (O z.1).sub z.2.1 z.2.2
  mul : Primrec fun z : α × σ × σ ↦ (O z.1).mul z.2.1 z.2.2
  div : Primrec fun z : α × σ × σ ↦ (O z.1).div z.2.1 z.2.2
  sin : Primrec₂ fun p i ↦ (O p).sin i
  exp : Primrec₂ fun p i ↦ (O p).exp i

variable {O : α → Ops σ}

private theorem step_primrec (ho : Uniform O) :
    Primrec₂ fun p l ↦ (O p).step l := by
  have hc : Primrec (fun l : α × List σ ↦ l.2.length.unpair) :=
    Primrec.unpair.comp (Primrec.list_length.comp .snd)
  have hi (i : ℕ) : PrimrecPred (fun l : α × List σ ↦ l.2.length.unpair.1 = i) :=
    Primrec.eq.comp (Primrec.fst.comp hc) (.const i)
  have ha := Primrec.snd.comp hc
  have hb := Primrec.unpair.comp ha
  have obs (f : α × List σ → ℕ) (h : Primrec f) :
      Primrec fun l : α × List σ ↦ l.2[f l]?.getD default :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp .snd h) (.const _)
  have hu := obs _ ha
  have hv := obs _ (Primrec.fst.comp hb)
  have hw := obs _ (Primrec.snd.comp hb)
  have hvw := Primrec.fst.pair (hv.pair hw)
  exact (Primrec.ite (hi 0) (ho.num.comp .fst ha) <|
    Primrec.ite (hi 1) (ho.arg.comp .fst) <|
    Primrec.ite (hi 2) (ho.add.comp hvw) <|
    Primrec.ite (hi 3) (ho.sub.comp hvw) <|
    Primrec.ite (hi 4) (ho.mul.comp hvw) <|
    Primrec.ite (hi 5) (ho.div.comp hvw) <|
    Primrec.ite (hi 6) (ho.sin.comp .fst hu) (ho.exp.comp .fst hu)).to₂

theorem uniform_run (ho : Uniform O) : Primrec₂ fun p n ↦ (O p).run n := by
  have hs := step_primrec ho
  have h : Primrec₂ (fun p n ↦ (O p).table n) :=
    Primrec.nat_rec (.const []) (g := fun a p ↦ p.2 ++ [(O a).step p.2])
      ((Primrec.list_concat.comp (Primrec.snd.comp .snd)
        (hs.comp .fst (Primrec.snd.comp .snd))).to₂)
  exact hs.comp₂ .left h

theorem run_primrec (ho : o.Effective) : Primrec o.run := by
  have hu : Uniform (fun _ : Unit ↦ o) := by
    refine ⟨ho.num.comp₂ .right, .const _, ?_, ?_, ?_, ?_, ho.sin.comp₂ .right,
      ho.exp.comp₂ .right⟩
    · exact ho.add.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    · exact ho.sub.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    · exact ho.mul.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    · exact ho.div.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  exact (uniform_run hu).comp (.const ()) .id

end Ops

/-- Substitute b for the variable of a. -/
def substitute (a b : Expr) : Expr :=
  fold ⟨.nat,b,.add,.sub,.mul,.div,.sin,.exp⟩ a

theorem eval_substitute (a b : Expr) (x : ℝ) :
    (a.substitute b).eval x = a.eval (b.eval x) := by
  unfold substitute
  induction a <;> simp [fold, eval, *]

theorem defined_substitute {a b : Expr} {x : ℝ} (hb : b.Defined x) (ha : a.Defined (b.eval x)) :
    (a.substitute b).Defined x := by
  unfold substitute
  induction a <;> simp [fold, Defined] at ha ⊢
  all_goals first | assumption | solve_by_elim | skip
  all_goals
    have he := fun z ↦ eval_substitute z b x
    unfold substitute at he
    grind

private def subOps (b : Expr) : Ops ℕ :=
  ⟨pair 0, b.code, fun x y ↦ pair 2 (pair x y), fun x y ↦ pair 3 (pair x y),
    fun x y ↦ pair 4 (pair x y), fun x y ↦ pair 5 (pair x y), pair 6, pair 7⟩

private theorem sub_effective (b : Expr) : (subOps b).Effective := by
  have h (i : ℕ) : Primrec (pair i) := Primrec₂.natPair.comp (.const _) .id
  exact ⟨h 0, (h 2).comp₂ Primrec₂.natPair, (h 3).comp₂ Primrec₂.natPair,
    (h 4).comp₂ Primrec₂.natPair, (h 5).comp₂ Primrec₂.natPair, h 6, h 7⟩

/-- A total code map, including on non-expression integers. -/
def substituteCode (b : Expr) : ℕ → ℕ := (subOps b).run

theorem substituteCode_primrec (b : Expr) : Primrec (substituteCode b) :=
  Ops.run_primrec (sub_effective b)

theorem substituteCode_spec (b a : Expr) :
    substituteCode b a.code = (a.substitute b).code := by
  unfold substituteCode substitute
  rw [Ops.run_code]
  unfold subOps
  induction a <;> simp [fold, code, *]

end Scalar.Expr
