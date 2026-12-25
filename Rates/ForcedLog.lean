import Rates.ForcedLogCheck

/-!
# The second-level upper bound for logarithmic expressions

At stage n test the estimate with overshoot n+1 and decay rate
1/(n+1). Increasing n weakens both requirements. For each n the
existence of a counterexample is computably enumerable.
-/

noncomputable section
namespace Rates
open Scalar Scalar.Numeric Real

namespace LogCheck

def overshoot (n : ℕ) := natQ (n+1)
def decay (n : ℕ) := invQ (overshoot n)

theorem overshoot_val (n : ℕ) : val (overshoot n) = (n:ℝ)+1 := by simp [overshoot]
theorem decay_val (n : ℕ) : val (decay n) = 1/((n:ℝ)+1) := by
  rw [decay,inv_val,overshoot_val,one_div]

theorem ges_discrete {f : ℝ → ℝ} :
    GES f ↔ ∃ n, Estimate f (val (overshoot n)) (val (decay n)) := by
  constructor
  · rintro ⟨K,c,hK,hc,h⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (max K (1/c))
    have hk : K ≤ val (overshoot n) := by
      rw [overshoot_val]
      linarith [(le_max_left _ _).trans hn]
    have hd : val (decay n) ≤ c := by
      have h' := (le_max_right _ _).trans hn
      rw [div_le_iff₀ hc] at h'
      rw [decay_val,div_le_iff₀ (by positivity)]
      linarith
    refine ⟨n,h.1,fun x y hy t ht => (h.2 x y hy t ht).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
    exact mul_le_mul hk (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hd) ht)) (exp_pos _).le (zero_le_one.trans (hK.trans hk))
  · rintro ⟨n,hn⟩
    exact ⟨_,_,by rw [overshoot_val]; simp,by rw [decay_val]; positivity,hn⟩

end LogCheck

open LogCheck

/-- This step depends only on a uniform semidecision of counterexamples
for rational estimates. -/
theorem ges_search {P : ℕ × QCode × QCode → Prop} (hP : REPred P) :
    ∃ p, Scalar.SigmaTwo p ∧ ∀ z : ℕ, ∀ f : ℝ → ℝ,
      (∀ K c : QCode, 1 ≤ val K → 0 < val c →
        ((¬ P (z,K,c)) ↔ Estimate f (val K) (val c))) → (p z ↔ GES f) := by
  let Q (z n : ℕ) := P (z,overshoot n,decay n)
  have hk : Primrec (fun z : ℕ × ℕ => overshoot z.2) :=
    natQ_pr.comp (Primrec.succ.comp .snd)
  have hq : Scalar.Enumerable Q :=
    Partrec.comp hP (Primrec.fst.pair (hk.pair (invQ_pr.comp hk))).to_comp
  refine ⟨fun z => ∃ n, ¬ Q z n, ⟨Q,hq,fun _ => Iff.rfl⟩, fun z f h => ?_⟩
  rw [ges_discrete]
  exact exists_congr fun n => h _ _ (by rw [overshoot_val]; simp) (by rw [decay_val]; positivity)

theorem log_upper : ∃ p, Scalar.SigmaTwo p ∧
    ∀ a : LogExpr, a.Everywhere → LocallyLipschitz a.eval → a.eval 0 = 0 →
      (p a.code ↔ GES a.eval) := by
  obtain ⟨P,hP,h⟩ := log_estimate_counter
  obtain ⟨p,hp,he⟩ := ges_search hP
  exact ⟨p,hp,fun a ha hf h0 => he _ _ (h a ha hf h0)⟩

end Rates
