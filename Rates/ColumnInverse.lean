import Rates.FastFields
import Rates.EncodingConsequences

/-! The finite-list algorithm of Lemma 5.2, including its termination promise. -/
namespace Rates

theorem ColumnEvidence.inverse {g : ℕ → ℝ → ℝ} {U : ℕ → ℕ → ℕ → Prop}
    (h : ColumnEvidence U g) :
    ∃ f : (ℕ × ℕ × List (ℕ × ℕ)) →. ℕ, Partrec f ∧
      ∀ e M : ℕ, ∀ L : List (ℕ × ℕ),
        (∀ j n, (j,n) ∈ L ↔ U e j n ∧ j ≤ 8*M) →
        ∃ r ∈ f (e,M,L), ∀ x : ℝ, |g e x| < M → |x| ≤ r := by
  obtain ⟨b,hb,hd,hs⟩ := h.recover
  obtain ⟨p,hp,hw⟩ := Encodes.list_sum hb hd
  let combine (z : ℕ × ℕ × List (ℕ × ℕ)) (r : ℕ) := 8*(z.2.1+1) + r
  have hc : Primrec₂ combine := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 8)
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp .fst)))) .snd
  refine ⟨_,Partrec.map (hp.comp (Computable.fst.pair (Computable.snd.comp .snd))) hc.to_comp,?_⟩
  intro e M L hL
  obtain ⟨r,hr,hu⟩ := hw e L (fun j n hj => ((hL j n).mp hj).1)
  refine ⟨_,Part.mem_map (combine (e,M,L)) hr,fun x hx => ?_⟩
  change |x| ≤ ((8*(M+1)+r:ℕ):ℝ)
  push_cast
  rcases le_total |x| (8*((M:ℝ)+1)) with hl|hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,n,m,hU,hm,hj,hm'⟩ := hs _ _ _ hx hl
  have hb : (1:ℝ)+m ≤ r := by exact_mod_cast hu _ _ ((hL _ _).mpr ⟨hU,hj⟩) m hm
  linarith [Nat.cast_nonneg (α := ℝ) M]
end Rates
