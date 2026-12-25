import Scalar.Ring

/-! Finite scalar inputs. Signed and rational constants use subtraction and division.
Definedness is checked separately at every division. -/
namespace Scalar
inductive Expr where
  | nat (n : ℕ)
  | var
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | sin (a : Expr)
  | exp (a : Expr)
  deriving DecidableEq
namespace Expr

def code : Expr → ℕ
  | nat n => Nat.pair 0 n
  | var => Nat.pair 1 0
  | add a b => Nat.pair 2 (Nat.pair a.code b.code)
  | sub a b => Nat.pair 3 (Nat.pair a.code b.code)
  | mul a b => Nat.pair 4 (Nat.pair a.code b.code)
  | div a b => Nat.pair 5 (Nat.pair a.code b.code)
  | sin a => Nat.pair 6 a.code
  | exp a => Nat.pair 7 a.code

theorem code_injective : Function.Injective code := by
  intro a
  induction a <;> intro b h <;> cases b <;> simp [code, Nat.pair_eq_pair] at h ⊢
  all_goals grind

noncomputable def eval : Expr → ℝ → ℝ
  | nat n, _ => n
  | var, x => x
  | add a b, x => a.eval x + b.eval x
  | sub a b, x => a.eval x - b.eval x
  | mul a b, x => a.eval x * b.eval x
  | div a b, x => a.eval x / b.eval x
  | sin a, x => Real.sin (a.eval x)
  | exp a, x => Real.exp (a.eval x)

def Defined : Expr → ℝ → Prop
  | nat _, _ | var, _ => True
  | add a b, x | sub a b, x | mul a b, x => a.Defined x ∧ b.Defined x
  | div a b, x => a.Defined x ∧ b.Defined x ∧ b.eval x ≠ 0
  | sin a, x | exp a, x => a.Defined x

noncomputable def field (a : Expr) (x : ℝ) := if x = 0 then 0 else a.eval x

@[simp] theorem field_zero (a : Expr) : a.field 0 = 0 := by simp [field]

def Regular (a : Expr) := ∀ x : ℝ, x ≠ 0 → a.Defined x

open scoped ContDiff in
def Valid (a : Expr) := a.Regular ∧ ContDiff ℝ ∞ a.field

end Expr

/-- A program may diverge outside the promise. The output 1 means yes. -/
def Solves (D P : Expr → Prop) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ a : Expr, D a →
    ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ P a)

def ZeroTest : Prop := Solves (fun a => a.Defined 0) (fun a => a.eval 0 = 0)

/-- A total computable map into input codes representing a given family off zero. -/
def Described (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
    ∀ e x, x ≠ 0 → (a e).Defined x ∧ (a e).eval x = F e x

end Scalar
