import Rates.Encoding.Effective
import Rates.EncodingConsequences
import OAI.NumberTheory.SingleFold.Main

/-! Section 3. The two-coordinate encoding theorem. -/

namespace Rates

namespace Encoding
variable {m : ℕ} {P : Poly m} {U : ℕ → ℕ → ℕ → Prop}

theorem Model.encodes (D : Model P) (hP : Represents P U) : Encodes U D.Q D.N := by
  refine ⟨D.restricted,D.label_restricted,D.even,D.label_even,fun _ => label_one _,
    fun e t h => (D.small e t h).1, fun e t h => (D.small e t h).2, D.peaks,
    ?_,?_,?_,⟨bound P D.M D.b,bound_partrec P D.M D.b,
      bound_dom hP D.M D.b,D.recover hP⟩⟩
  · intro e he x
    by_contra! h
    obtain ⟨k,hk,_⟩ := D.extract e x h
    exact he _ _ ((hP e (block k none) (block k (some none))).1.mpr ⟨aux k,hk⟩)
  · intro e hf
    obtain ⟨B,hB⟩ := finite_fiber_bound (bound P D.M D.b) e hf
    refine ⟨|B|,fun x => ?_⟩
    by_cases h : D.Q e x < x^2
    · obtain ⟨j,n,z,hu,hz,_,hg⟩ := D.recover hP e x h
      linarith [hB j n z hu hz, le_abs_self B]
    · linarith [abs_nonneg B]
  · intro e j n hu
    obtain ⟨w,hw⟩ := (hP e j n).1.mp hu
    let V : Slot m → ℕ := fun i => i.elim j (fun i => i.elim n w)
    obtain ⟨k,hk⟩ := block_surjective V
    have hr : residual P e k = 0 := by unfold residual; rw [hk]; exact hw
    obtain ⟨r,h₁,he,hnorm,hq,hN⟩ := D.root e k hr
    have hj := (block_le_norm_sq k none).trans hnorm
    have hn := (block_le_norm_sq k (some none)).trans hnorm
    rw [hk] at hj hn hN
    exact ⟨r,h₁,he,hj,hn,hq,hN⟩

end Encoding

theorem encode_relation {U : ℕ → ℕ → ℕ → Prop}
    (hU : REPred fun p : ℕ × ℕ × ℕ => U p.1 p.2.1 p.2.2) :
    ∃ Q N, Encodes U Q N := by
  have hc (i : Fin 3) : Primrec (fun a : Fin 3 → ℕ => a i) :=
    Primrec.fin_app.comp Primrec.id (.const i)
  have h : REPred fun a : Fin 3 → ℕ => U (a 0) (a 1) (a 2) :=
    Partrec.comp hU ((hc 0).pair ((hc 1).pair (hc 2))).to_comp
  obtain ⟨m,_,P,hp⟩ := OAI.SingleFold.main 3 (by decide) {a | U (a 0) (a 1) (a 2)} h
  have hP : Encoding.Represents P U := fun e j n => hp ![e,j,n]
  obtain ⟨D⟩ := Encoding.model P
  exact ⟨D.Q,D.N,D.encodes hP⟩

end Rates
