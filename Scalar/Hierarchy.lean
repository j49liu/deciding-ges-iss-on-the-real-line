import Scalar.Computation

/-! Arithmetical classes on natural numbers and finite sections of enumerable relations. -/
namespace Scalar

def SigmaTwo (p : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → Prop, Enumerable R ∧ ∀ e, p e ↔ ∃ n, ¬ R e n

def PiTwo (p : ℕ → Prop) : Prop := SigmaTwo fun e => ¬ p e

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_re {α : Type} [Primcodable α] {P : α → ℕ → Prop}
    (h : ComputablePred (fun p : α × ℕ => P p.1 p.2)) :
    REPred (fun x => ∃ n, P x n) := by
  classical
  have hp : Partrec (fun x => Nat.rfind (fun n => Part.some (decide (P x n)))) :=
    Partrec.rfind h.decide.partrec
  exact hp.dom_re.of_eq fun x => by
    rw [Nat.rfind_dom]
    simp [Part.mem_some_iff]

/-- The definition by an existential quantifier over a co-enumerable predicate
includes every existential-universal formula with computable matrix. -/
theorem sigmaTwo_of_matrix {P : ℕ → ℕ → ℕ → Prop}
    (h : ComputablePred fun a : (ℕ × ℕ) × ℕ => P a.1.1 a.1.2 a.2) :
    SigmaTwo fun e => ∃ n, ∀ m, P e n m := by
  refine ⟨fun e n => ∃ m, ¬P e n m, exists_re (P := fun (a : ℕ × ℕ) m => ¬P a.1 a.2 m) h.not, ?_⟩
  simp


open Encodable Denumerable Nat.Partrec.Code

/-- A uniform bounded approximation with primitive recursive matrix. -/
theorem bounded_matrix {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ b : α → ℕ, Primrec b ∧ ∀ a, p a ↔ Machine.Predicate (b a) := by
  unfold REPred Partrec at hp
  obtain ⟨c, hc⟩ := exists_code.mp hp
  let b (a : α) := Machine.encodeInstance c (encode a)
  refine ⟨b, Machine.encodeInstance_primrec₂.comp (.const c) Primrec.encode, fun a => ?_⟩
  change p a ↔ (Machine.partialEval (b a)).Dom
  rw [show Machine.partialEval (b a) =
      Part.bind (decode (α := α) (encode a))
        (fun a => (Part.assert (p a) fun _ => Part.some ()).map encode) by
    simp only [b, Machine.partialEval, Machine.program_encodeInstance, Machine.data_encodeInstance]
    rw [hc]]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
  change p a ↔ ∃ _ : p a, True
  simp

/-- A label k is enumerated once all k smaller candidates have been refuted. -/
theorem finite_sections {p : ℕ → Prop} (hp : SigmaTwo p) :
    ∃ U, Enumerable U ∧ ∀ e, p e ↔ Set.Finite {n | U e n} := by
  obtain ⟨R, hR, hp⟩ := hp
  obtain ⟨b, hb, hr⟩ := bounded_matrix (p := fun a : ℕ × ℕ => R a.1 a.2) hR
  let T (x e : ℕ) := Machine.BoundedTrace (b (e.unpair.1, x)) e.unpair.2
  have ht : PrimrecRel T := Machine.boundedTrace_primrecRel.comp
    (hb.comp (((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).pair Primrec.fst))
    ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd)
  let W (a : ℕ × ℕ) (s : ℕ) := ∀ x < a.2, T x (Nat.pair a.1 s)
  have hw : PrimrecRel W := ht.forall_lt.comp (Primrec.snd.comp Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine ⟨fun e k => ∃ s, W (e,k) s, exists_re (P := W) (PrimrecPred.computablePred hw), ?_⟩
  intro e
  rw [hp]
  constructor
  · rintro ⟨n, hn⟩
    refine (Set.finite_Iic n).subset fun k hk => Set.mem_Iic.mpr (le_of_not_gt fun hk' => hn ?_)
    obtain ⟨s, hs⟩ := hk
    apply (hr (e,n)).mpr
    exact Machine.boundedTrace_sound (by simpa [T] using hs n hk')
  · intro hf
    by_contra! he
    obtain ⟨M,hM⟩ := hf.bddAbove
    have h : ∀ n, ∃ s, Machine.BoundedTrace (b (e,n)) s :=
      fun n => (Machine.predicate_iff_exists_bound _).mp ((hr (e,n)).mp (he n))
    choose t ht' using h
    obtain ⟨s,hs⟩ := ((Set.finite_Iio (M+1)).image t).bddAbove
    apply Nat.not_succ_le_self M
    apply hM
    refine ⟨s, fun x hx => ?_⟩
    simp only [T, Nat.unpair_pair]
    exact Machine.boundedTrace_mono (hs ⟨x, hx, rfl⟩) (ht' x)

end Scalar
