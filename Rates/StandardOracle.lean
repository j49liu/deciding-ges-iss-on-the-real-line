import Rates.OracleTable

/-! Equivalence with Mathlib's standard notion of computability relative to
one total oracle. Given a table simulator, search over the lengths of the
oracle prefix and the running time of the simulator simultaneously. -/

noncomputable section
namespace Rates
open Standard Scalar Filter

private theorem of_sim {O g : ℕ → ℕ} (h : Sim O (g : ℕ →. ℕ)) :
    Algorithm (fun _ : Unit => O) (fun _ => g) := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨b,hb,he⟩ := bounded_matrix hF.dom_re
  let r (x k : ℕ) := Machine.BoundedTrace (b (tab O k.unpair.1,x)) k.unpair.2
  have hr : ∀ x, ∃ k, r x k := by
    intro x
    obtain ⟨n,hn⟩ := ((h x).complete (g x) (Part.mem_some_iff.mpr rfl)).exists
    obtain ⟨s,hs⟩ := (Machine.predicate_iff_exists_bound _).mp ((he _).mp hn.choose)
    exact ⟨Nat.pair n s,by simpa only [r,Nat.unpair_pair] using hs⟩
  let A := fun _ : Unit => O
  have ht : Algorithm A (fun _ => tab O) := Algorithm.query.tabulate
  have hu : Algorithm A (fun _ (p : ℕ × ℕ) => p.2.unpair) :=
    Algorithm.pr (Primrec.unpair.comp .snd)
  have hp : Algorithm A (fun _ (p : ℕ × ℕ) => (tab O p.2.unpair.1,p.1)) :=
    (ht.comp (Algorithm.fst.comp hu)).pair .fst
  have hs := ((hp.map hb).pair (Algorithm.snd.comp hu)).map
    (PrimrecPred.decide Machine.boundedTrace_primrecRel)
  let k (x : ℕ) := Nat.find (hr x)
  have hk : Algorithm A (fun _ => k) := hs.least (fun _ x =>
    ⟨decide_eq_true (Nat.find_spec (hr x)),fun _ hl => decide_eq_false (Nat.find_min (hr x) hl)⟩)
  apply (hp.comp (Algorithm.id.pair hk)).finish hF
  intro i x
  have hd := (he (tab O (k x).unpair.1,x)).mpr
    (Machine.boundedTrace_sound (Nat.find_spec (hr x)))
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  have hy' := Part.mem_some_iff.mp ((h x).sound _ y hy)
  exact hy' ▸ hy

theorem algorithm_iff {O : ℕ → ℕ} {g : ℕ → ℕ} :
    Algorithm (fun _ : Unit => O) (fun _ => g) ↔ ComputableIn {(O : ℕ →. ℕ)} g :=
  ⟨fun h => h.computableIn (), fun h => of_sim
    (Sim.of_recursive (RecursiveIn.iff_nat.mp h.recursiveIn))⟩

end Rates
