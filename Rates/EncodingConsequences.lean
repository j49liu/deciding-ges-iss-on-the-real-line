import Rates.EncodingDefs

/-! Quantitative consequences of the encoding for finite sets of pairs and
for finite columns. -/

namespace Rates
open Filter Set Topology

theorem finite_fiber_bound (b : ℕ × ℕ × ℕ →. ℕ) (e : ℕ)
    {s : Set (ℕ × ℕ)} (hs : s.Finite) :
    ∃ B : ℝ, ∀ j n m, (j,n) ∈ s → m ∈ b (e,j,n) → (m:ℝ)^2 ≤ B := by
  let f (p : ℕ × ℕ) := {x : ℝ | ∃ m ∈ b (e,p), (m:ℝ)^2 = x}
  have hf : ∀ p, (f p).Finite := by
    intro p
    apply Set.Subsingleton.finite
    rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
    rw [Part.mem_unique hm hn]
  obtain ⟨B,hB⟩ := (hs.biUnion (fun p _ => hf p)).bddAbove
  exact ⟨B,fun j n m hs' hm => hB (mem_iUnion₂.mpr ⟨(j,n),hs',m,hm,rfl⟩)⟩

namespace Encodes
variable {U : ℕ → ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ} {N : ℝ → ℝ}

theorem derivative_bound (h : Encodes U Q N) :
    ∃ C d : ℕ, 40 ≤ C ∧ 1 ≤ d ∧ ∀ e x,
      |deriv (Q e) x| + |deriv N x| ≤ C * (1 + e + |x|)^d := by
  obtain ⟨a,k,ha,hq⟩ := h.q.derivative_bound 1
  obtain ⟨b,l,hb,hn⟩ := h.label.derivative_bound 1
  obtain ⟨C,hC⟩ := exists_nat_ge (max (a+b) 40)
  have h40 : (40:ℝ) ≤ C := (le_max_right _ _).trans hC
  refine ⟨C,k+l+1,by exact_mod_cast h40,by omega,?_⟩
  intro e x
  have h1 : 1 ≤ (1:ℝ) + e + |x| := by linarith [abs_nonneg x,Nat.cast_nonneg (α := ℝ) e]
  rw [← iteratedDeriv_one, ← iteratedDeriv_one]
  apply le_trans (add_le_add (hq e x) (hn e x))
  apply le_trans _ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) (by positivity))
  rw [add_mul]
  gcongr <;> omega

theorem bounded_columns (h : Encodes U Q N) (e : ℕ)
    (hf : ∀ j, Set.Finite {n | U e j n}) :
    Tendsto (fun x => max (Q e x) (N x)) atTop atTop := by
  obtain ⟨b,_,_,hr⟩ := h.recover
  apply tendsto_atTop.2
  intro A
  obtain ⟨J,hJ⟩ := exists_nat_ge (4*A)
  have hs := (Set.finite_Iic J).biUnion (fun j _ => (hf j).image (Prod.mk j))
  obtain ⟨B,hB⟩ := finite_fiber_bound b e hs
  filter_upwards [eventually_ge_atTop (A+|B|+1)] with x hx
  by_contra! hh
  obtain ⟨hq,hn⟩ := max_lt_iff.mp hh
  have hsq : A + |B| < x^2 := by nlinarith [sq_nonneg (x-1/2)]
  obtain ⟨j,n,m,hu,hm,hj,hx'⟩ := hr e x (by linarith [abs_nonneg B])
  have hj' : j ≤ J := by exact_mod_cast (show (j:ℝ) ≤ J by linarith)
  have h' := hB j n m (mem_iUnion₂.mpr ⟨j,hj',n,hu,rfl⟩) hm
  linarith [le_abs_self B]

private abbrev Input := ℕ × List (ℕ × ℕ)
private abbrev Program := ℕ × ℕ × ℕ →. ℕ

private def entry (a : Input) (i : ℕ) := (a.1,a.2[i]?.getD (0,0))

private def step (b : Program) (a : Input) (y : ℕ × ℕ) : Part ℕ :=
  (b (entry a y.1)).map (fun m => y.2 + m)

/-- An initial one plus the sum of the bounds on the first i boxes. -/
private def run (b : Program) (a : Input) (i : ℕ) : Part ℕ :=
  Nat.rec (Part.some 1) (fun k t => t.bind fun n => step b a (k,n)) i

private theorem entry_prim : Primrec fun y : Input × (ℕ × ℕ) => entry y.1 y.2.1 :=
  (Primrec.fst.comp Primrec.fst).pair (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (.const (0,0)))

private theorem step_partrec {b : Program} (hb : Partrec b) : Partrec₂ (step b) := by
  have hg : Computable₂ (fun (y : Input × (ℕ × ℕ)) m => y.2.2 + m) :=
    (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp
  exact Partrec.map (hb.comp entry_prim.to_comp) hg

private theorem run_partrec {b : Program} (hb : Partrec b) :
    Partrec fun a : Input => run b a a.2.length := by
  have hf : Computable (fun a : Input => a.2.length) := (Primrec.list_length.comp Primrec.snd).to_comp
  have hg : Partrec (fun _ : Input => Part.some (1:ℕ)) := Partrec.some.comp (Computable.const 1)
  exact Partrec.nat_rec hf hg (step_partrec hb)

private theorem run_bound (b : Program) (a : Input) (i : ℕ)
    (hd : ∀ k < i, (b (entry a k)).Dom) :
    ∃ r ∈ run b a i, 1 ≤ r ∧ ∀ k < i, ∀ m ∈ b (entry a k), 1 + m ≤ r := by
  induction i with
  | zero => exact ⟨1,Part.mem_some_iff.mpr rfl,le_rfl,by simp⟩
  | succ i ih =>
    obtain ⟨r,hr,hr₁,hb⟩ := ih fun k hk => hd k (by omega)
    obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp (hd i (by omega))
    refine ⟨r+n,Part.mem_bind (g := fun z => step b a (i,z)) hr
      (Part.mem_map (fun m => r+m) hn),by omega,?_⟩
    intro k hk m hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
    · exact (hb k h m hm).trans (Nat.le_add_right _ _)
    · subst k
      rw [Part.mem_unique hm hn]
      omega

/-- The algorithm in (v) halts on a complete finite list. M need not be
passed to the algorithm itself, since the list already selects the columns. -/
theorem inverse (h : Encodes U Q N) :
    ∃ f : ℕ × List (ℕ × ℕ) →. ℕ, Partrec f ∧
      ∀ e M : ℕ, ∀ L : List (ℕ × ℕ),
        (∀ j n, (j,n) ∈ L ↔ U e j n ∧ j ≤ 4*M) →
        ∃ r ∈ f (e,L), ∀ x : ℝ, 2 ≤ x → Q e x ≤ 1 → N x ≤ M → x ≤ r := by
  obtain ⟨b,hb,hd,hr⟩ := h.recover
  refine ⟨_,run_partrec hb,?_⟩
  intro e M L hL
  have hdom : ∀ k < L.length, (b (entry (e,L) k)).Dom := by
    intro k hk
    simpa [entry,List.getElem?_eq_getElem hk] using
      hd e (L[k]).1 (L[k]).2 ((hL _ _).mp (by simp)).1
  obtain ⟨r,hr',_,hu⟩ := run_bound b (e,L) _ hdom
  refine ⟨r,hr',?_⟩
  intro x hx hq hn
  obtain ⟨j,n,m,hU,hm,hj,hs⟩ := hr e x (by nlinarith)
  have hj' : j ≤ 4*M := by exact_mod_cast (show (j:ℝ) ≤ 4*(M:ℝ) by linarith)
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp ((hL j n).mpr ⟨hU,hj'⟩)
  have hb' : 1 + m ≤ r := hu k hk m (by simpa [entry,List.getElem?_eq_getElem hk,he])
  have hm' : 1 + (m:ℝ) ≤ r := by exact_mod_cast hb'
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Sum bounds for the accepted pairs in a supplied list. -/
theorem list_sum {b : ℕ × ℕ × ℕ →. ℕ} (hb : Partrec b)
    (hd : ∀ e j n, U e j n → (b (e,j,n)).Dom) :
    ∃ f : ℕ × List (ℕ × ℕ) →. ℕ, Partrec f ∧
      ∀ e (L : List (ℕ × ℕ)), (∀ j n, (j,n) ∈ L → U e j n) →
        ∃ r ∈ f (e,L), ∀ j n, (j,n) ∈ L → ∀ m ∈ b (e,j,n), 1 + m ≤ r := by
  refine ⟨_,run_partrec hb,?_⟩
  intro e L hL
  have hdom : ∀ k < L.length, (b (entry (e,L) k)).Dom := by
    intro k hk
    simpa [entry,List.getElem?_eq_getElem hk] using
      hd e (L[k]).1 (L[k]).2 (hL _ _ (by simp))
  obtain ⟨r,hr,_,hu⟩ := run_bound b (e,L) _ hdom
  refine ⟨r,hr,fun j n hmem m hm => ?_⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hmem
  exact hu k hk m (by simpa [entry,List.getElem?_eq_getElem hk,he])

end Encodes
end Rates
