import Rates.OracleSound

/-! Simulation with finite prefixes of a total oracle. Every answer is
correct. Once the table is long enough, the simulator returns the answer
of every converging computation on the chosen input. -/

noncomputable section
namespace Rates.Standard
open Filter

structure Approx {α : Type} (F : ℕ →. α) (f : Part α) : Prop where
  sound : ∀ n y, y ∈ F n → y ∈ f
  complete : ∀ y, y ∈ f → ∀ᶠ n in atTop, y ∈ F n

namespace Approx
variable {α β : Type} {F : ℕ →. α} {f : Part α}

theorem same (p : Part α) : Approx (fun _ => p) p :=
  ⟨fun _ _ h => h,fun _ h => Eventually.of_forall (fun _ => h)⟩

theorem map (h : Approx F f) (g : α → β) :
    Approx (fun n => (F n).map g) (f.map g) := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,rfl⟩ := (Part.mem_map_iff g).mp hy
    exact Part.mem_map _ (h.sound _ _ hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (Part.mem_map_iff g).mp hy
    filter_upwards [h.complete x hx] with n hn using Part.mem_map _ hn

theorem bind {G : ℕ → α →. β} {g : α →. β} (h : Approx F f)
    (hg : ∀ a, Approx (fun n => G n a) (g a)) :
    Approx (fun n => (F n).bind (G n)) (f.bind g) := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,hy⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind (h.sound _ _ hx) ((hg x).sound _ _ hy)
  · intro y hy
    obtain ⟨x,hx,hy⟩ := Part.mem_bind_iff.mp hy
    filter_upwards [h.complete x hx,(hg x).complete _ hy] with n hn hn' using
      Part.mem_bind hn hn'

theorem rfind {G : ℕ → ℕ →. Bool} {g : ℕ →. Bool}
    (h : ∀ k, Approx (fun n => G n k) (g k)) :
    Approx (fun n => Nat.rfind (G n)) (Nat.rfind g) := by
  constructor
  · intro n y hy
    obtain ⟨ht,hf⟩ := Nat.mem_rfind.mp hy
    exact Nat.mem_rfind.mpr ⟨(h y).sound n _ ht,fun {k} hk => (h k).sound n _ (hf hk)⟩
  · intro y hy
    obtain ⟨ht,hf⟩ := Nat.mem_rfind.mp hy
    have hall : ∀ᶠ n in atTop, ∀ k < y, false ∈ G n k :=
      (eventually_all_finite (Set.finite_Iio y)).mpr (fun k hk => (h k).complete _ (hf hk))
    filter_upwards [(h y).complete _ ht,hall] with n hn hh using
      Nat.mem_rfind.mpr ⟨hn,fun {k} hk => hh k hk⟩
end Approx

abbrev Table := List ℕ
def tab (O : ℕ → ℕ) (n : ℕ) : Table := (List.range n).map O

def Sim (O : ℕ → ℕ) (f : ℕ →. ℕ) : Prop :=
  ∃ F : Table × ℕ →. ℕ, Partrec F ∧ ∀ x, Approx (fun n => F (tab O n,x)) (f x)

namespace Sim
variable {O : ℕ → ℕ} {f g : ℕ →. ℕ}

theorem ordinary (h : Partrec f) : Sim O f :=
  ⟨_,h.comp Computable.snd,fun x => Approx.same (f x)⟩

theorem query (O : ℕ → ℕ) : Sim O (O : ℕ →. ℕ) := by
  have h : Computable (fun p : Table × ℕ => p.1[p.2]?) := Computable.list_getElem?
  refine ⟨_,h.ofOption,fun x => ⟨?_,?_⟩⟩
  · intro n y hy
    rw [Part.mem_coe] at hy
    by_cases hxn : x < n
    · simpa [eq_comm,tab,List.getElem?_eq_getElem (show x < (List.range n).length by simpa)] using hy
    · simp [tab,List.getElem?_eq_none (show (List.range n).length ≤ x by simpa using Nat.le_of_not_gt hxn)] at hy
  · intro y hy
    filter_upwards [eventually_gt_atTop x] with n hn
    rw [Part.mem_coe]
    simpa [eq_comm,tab,List.getElem?_eq_getElem (show x < (List.range n).length by simpa)] using hy

theorem comp (hf : Sim O f) (hg : Sim O g) :
    Sim O (fun n => (g n).bind f) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have h : Partrec₂ (fun (a : Table × ℕ) b => F (a.1,b)) :=
    hF.comp ((Computable.fst.comp .fst).pair .snd)
  refine ⟨_,Partrec.bind hG h,fun x => ?_⟩
  exact (hg x).bind (G := fun n y => F (tab O n,y)) hf

theorem pair (hf : Sim O f) (hg : Sim O g) :
    Sim O (fun n => (f n).bind fun x => (g n).map (Nat.pair x)) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have hmap : Computable₂ (fun (x : (Table × ℕ) × ℕ) y => Nat.pair x.2 y) :=
    (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd).to_comp
  have h : Partrec₂ (fun (a : Table × ℕ) x => (G a).map (Nat.pair x)) :=
    Partrec.map (hG.comp Computable.fst) hmap
  refine ⟨_,Partrec.bind hF h,fun z => ?_⟩
  exact (hf z).bind (G := fun n x => (G (tab O n,z)).map (Nat.pair x))
    (fun x => (hg z).map _)

theorem prec (hf : Sim O f) (hg : Sim O g) :
    Sim O (fun p => Nat.rec (f p.unpair.1)
      (fun k a => a.bind fun i => g (Nat.pair p.unpair.1 (Nat.pair k i))) p.unpair.2) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  let t (a : Table × ℕ) := a.2.unpair.2
  let base (a : Table × ℕ) := F (a.1,a.2.unpair.1)
  let step (a : Table × ℕ) (r : ℕ × ℕ) := G (a.1,Nat.pair a.2.unpair.1 (Nat.pair r.1 r.2))
  have hu : Primrec fun a : Table × ℕ => a.2.unpair := Primrec.unpair.comp .snd
  have ht : Computable t := (Primrec.snd.comp hu).to_comp
  have hb : Partrec base := hF.comp (Primrec.fst.pair (Primrec.fst.comp hu)).to_comp
  have hs : Partrec₂ step := hG.comp ((Primrec.fst.comp .fst).pair
    (Primrec₂.natPair.comp (Primrec.fst.comp (hu.comp .fst))
      (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)))).to_comp
  refine ⟨_,Partrec.nat_rec ht hb hs,fun x => ?_⟩
  dsimp [t,base,step]
  induction x.unpair.2 with
  | zero => exact hf _
  | succ k ih =>
    exact ih.bind (G := fun n i => G (tab O n,Nat.pair x.unpair.1 (Nat.pair k i)))
      (fun _ => hg _)

theorem rfind (hf : Sim O f) :
    Sim O (fun a => Nat.rfind fun k => (f (Nat.pair a k)).map (fun m => decide (m=0))) := by
  obtain ⟨F,hF,hf⟩ := hf
  let test (a : Table × ℕ) (k : ℕ) :=
    (F (a.1,Nat.pair a.2 k)).map (fun m => decide (m=0))
  have h : Primrec fun z : (Table × ℕ) × ℕ => (z.1.1,Nat.pair z.1.2 z.2) :=
    (Primrec.fst.comp .fst).pair (Primrec₂.natPair.comp (Primrec.snd.comp .fst) .snd)
  have ht : Partrec₂ test := Partrec.map (hF.comp h.to_comp)
    (g := fun _ m => decide (m=0)) (Primrec.eq.comp .snd (.const 0)).decide.to_comp
  refine ⟨_,Partrec.rfind ht,fun x => ?_⟩
  exact Approx.rfind (G := fun n => test (tab O n,x)) (fun k => (hf (Nat.pair x k)).map (fun m => decide (m=0)))

theorem of_recursive (h : Nat.RecursiveIn {(O : ℕ →. ℕ)} f) : Sim O f := by
  induction h with
  | zero => exact ordinary (Computable.const 0).partrec
  | succ => exact ordinary Computable.succ.partrec
  | left => exact ordinary (Computable.fst.comp Computable.unpair).partrec
  | right => exact ordinary (Computable.snd.comp Computable.unpair).partrec
  | oracle g hg =>
    rw [Set.mem_singleton_iff] at hg
    subst g
    exact query O
  | pair _ _ hf hg => exact hf.pair hg
  | comp _ _ hf hg => exact hf.comp hg
  | prec _ _ hf hg => exact hf.prec hg
  | rfind _ hf => exact hf.rfind
end Sim
end Rates.Standard
