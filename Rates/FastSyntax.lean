import Rates.Ring

/-! # The two additional expression classes for growth bounds -/

noncomputable section
namespace Rates

/-- Division-free expressions with sine and exponential. -/
inductive Exponential : (ℕ → ℝ → ℝ) → Prop where
  | const (z : ℤ) : Exponential (fun _ _ => (z : ℝ))
  | param : Exponential (fun e _ => (e : ℝ))
  | time : Exponential (fun _ x => x)
  | add {f g} (hf : Exponential f) (hg : Exponential g) : Exponential (fun e x => f e x + g e x)
  | mul {f g} (hf : Exponential f) (hg : Exponential g) : Exponential (fun e x => f e x * g e x)
  | sin {f} (hf : Exponential f) : Exponential (fun e x => Real.sin (f e x))
  | exp {f} (hf : Exponential f) : Exponential (fun e x => Real.exp (f e x))

/-- Arithmetic, sine and logarithm with all domain conditions checked. -/
inductive Logarithmic : (ℕ → ℝ → ℝ) → Prop where
  | const (z : ℤ) : Logarithmic (fun _ _ => (z : ℝ))
  | param : Logarithmic (fun e _ => (e : ℝ))
  | time : Logarithmic (fun _ x => x)
  | add {f g} (hf : Logarithmic f) (hg : Logarithmic g) : Logarithmic (fun e x => f e x + g e x)
  | mul {f g} (hf : Logarithmic f) (hg : Logarithmic g) : Logarithmic (fun e x => f e x * g e x)
  | sin {f} (hf : Logarithmic f) : Logarithmic (fun e x => Real.sin (f e x))
  | div {f g} (hf : Logarithmic f) (hg : Logarithmic g) (h : ∀ e x, g e x ≠ 0) :
      Logarithmic (fun e x => f e x / g e x)
  | log {f} (hf : Logarithmic f) (h : ∀ e x, 0 < f e x) :
      Logarithmic (fun e x => Real.log (f e x))

variable {f g : ℕ → ℝ → ℝ}

namespace Exponential

theorem one : Exponential (fun _ _ => 1) := by simpa using const 1
theorem neg (hf : Exponential f) : Exponential (fun e x => -f e x) := by
  simpa using (const (-1)).mul hf
theorem sub (hf : Exponential f) (hg : Exponential g) : Exponential (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem pow (hf : Exponential f) (n : ℕ) : Exponential (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem entire (hf : Exponential f) (e : ℕ) : Scalar.EntireExtension (f e) := by
  induction hf with
  | const k => exact ⟨fun _ => ((k : ℝ) : ℂ), differentiable_const _, fun _ => rfl⟩
  | param => exact ⟨fun _ => ((e : ℝ) : ℂ), differentiable_const _, fun _ => rfl⟩
  | time => exact ⟨id, differentiable_id, fun _ => rfl⟩
  | add _ _ i j =>
    obtain ⟨F,hF,hf⟩ := i
    obtain ⟨G,hG,hg⟩ := j
    exact ⟨F + G, hF.add hG, fun x => by simp [hf, hg]⟩
  | mul _ _ i j =>
    obtain ⟨F,hF,hf⟩ := i
    obtain ⟨G,hG,hg⟩ := j
    exact ⟨F * G, hF.mul hG, fun x => by simp [hf, hg]⟩
  | sin _ i =>
    obtain ⟨F,hF,hf⟩ := i
    exact ⟨fun z => Complex.sin (F z), hF.csin, fun x => by simp [hf]⟩
  | exp _ i =>
    obtain ⟨F,hF,hf⟩ := i
    exact ⟨fun z => Complex.exp (F z), hF.cexp, fun x => by simp [hf]⟩

theorem analytic (hf : Exponential f) (e : ℕ) : AnalyticOnNhd ℝ (f e) Set.univ := by
  intro x _
  induction hf with
  | const | param => exact analyticAt_const
  | time => exact analyticAt_id
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sin _ i => exact Real.analyticAt_sin.comp i
  | exp _ i => exact i.rexp

end Exponential

theorem Restricted.exponential (hf : Restricted f) : Exponential f := by
  induction hf with
  | const z => exact .const z
  | param => exact .param
  | time => exact .time
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sin j _ => exact (Exponential.time.pow j).sin
  | nested j _ => exact (Exponential.time.mul (Exponential.time.pow j).sin).sin

namespace Logarithmic

theorem one : Logarithmic (fun _ _ => 1) := by simpa using const 1
theorem natCast (n : ℕ) : Logarithmic (fun _ _ => (n : ℝ)) := by simpa using const n
theorem neg (hf : Logarithmic f) : Logarithmic (fun e x => -f e x) := by
  simpa using (const (-1)).mul hf
theorem sub (hf : Logarithmic f) (hg : Logarithmic g) : Logarithmic (fun e x => f e x - g e x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem pow (hf : Logarithmic f) (n : ℕ) : Logarithmic (fun e x => f e x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem analytic (hf : Logarithmic f) (e : ℕ) : AnalyticOnNhd ℝ (f e) Set.univ := by
  intro x _
  induction hf with
  | const | param => exact analyticAt_const
  | time => exact analyticAt_id
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sin _ i => exact Real.analyticAt_sin.comp i
  | div _ _ h i j => exact i.div j (h e x)
  | log _ h i => exact i.log (h e x)

end Logarithmic

theorem Restricted.compose_logarithmic (hf : Restricted f) (hg : Logarithmic g) :
    Logarithmic (fun e x => f e (g e x)) := by
  induction hf with
  | const z => exact .const z
  | param => exact .param
  | time => exact hg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sin j _ => exact (hg.pow j).sin
  | nested j _ => exact (hg.mul (hg.pow j).sin).sin

end Rates
