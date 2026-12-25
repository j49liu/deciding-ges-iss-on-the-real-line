import Rates.Compact

/-!
# Rational enclosures of a logarithm

At precision n we try the first n rational balls as output enclosures.
A ball passes when exponential enclosures of its endpoints lie strictly
to the left and right of the entire input ball. We retain a passing
ball of minimum radius. For any input balls converging to a positive
point, the selected radii tend to zero.
-/
noncomputable section

namespace Rates
open Scalar Scalar.Numeric Filter Denumerable Encodable
open scoped Topology

namespace LogBall

abbrev Pair := QCode × QCode
abbrev Input := Box × ℕ

def norm (b : Box) : Box := (b.1,absQ b.2.1,b.2.2)

def expQ (q : QCode) (n : ℕ) := (Box.pt q).exp n

def lower (p : Input) (q : Pair) :=
  (norm p.1).add (expQ (subQ q.1 q.2) p.2).neg

def upper (p : Input) (q : Pair) :=
  (expQ (addQ q.1 q.2) p.2).add (norm p.1).neg

open Classical in
def trial (p : Input) (q : Pair) : Box :=
  (q.1, q.2, decide ((lower p q).pos ∧ (upper p q).pos))

open Classical in
def better (a b : Box) :=
  if a.Valid ∧ (¬b.Valid ∨ ltQ a.2.1 b.2.1) then a else b

def best (p : Input) (n : ℕ) : Box :=
  Nat.rec (natQ 0,natQ 0,false) (fun k r => better (trial p (ofNat Pair k)) r) n

def log (b : Box) (n : ℕ) : Box := best (b,n) n

theorem norm_pr : Primrec norm :=
  Primrec.fst.pair ((absQ_pr.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd))

theorem expQ_pr : Primrec₂ expQ := Box.exp_pr.comp₂ (Box.pt_pr.comp₂ .left) .right

theorem trial_pr : Primrec₂ trial := by
  classical
  have hc : Primrec (fun z : Input × Pair => z.2.1) := Primrec.fst.comp .snd
  have hr : Primrec (fun z : Input × Pair => z.2.2) := Primrec.snd.comp .snd
  have hn : Primrec (fun z : Input × Pair => z.1.2) := Primrec.snd.comp .fst
  have hb : Primrec (fun z : Input × Pair => norm z.1.1) := norm_pr.comp (Primrec.fst.comp .fst)
  have hl : Primrec (fun z : Input × Pair => lower z.1 z.2) :=
    Box.add_pr.comp hb (Box.neg_pr.comp (expQ_pr.comp (subQ_pr.comp hc hr) hn))
  have hu : Primrec (fun z : Input × Pair => upper z.1 z.2) :=
    Box.add_pr.comp (expQ_pr.comp (addQ_pr.comp hc hr) hn) (Box.neg_pr.comp hb)
  exact hc.pair (hr.pair ((Box.pos_pr.comp hl).and (Box.pos_pr.comp hu)).decide)

theorem better_pr : Primrec₂ better := by
  classical
  have h : PrimrecPred Box.Valid := Primrec.eq.comp (Primrec.snd.comp .snd) (.const true)
  have hr : Primrec (fun b : Box => b.2.1) := Primrec.fst.comp .snd
  exact Primrec.ite ((h.comp .fst).and ((h.comp .snd).not.or
    (ltQ_pr.comp (hr.comp .fst) (hr.comp .snd)))) .fst .snd

theorem best_pr : Primrec₂ best :=
  Primrec.nat_rec (f := fun _ : Input => (natQ 0,natQ 0,false)) (.const _)
    (g := fun p r => better (trial p (ofNat Pair r.1)) r.2)
    (better_pr.comp₂ (trial_pr.comp₂ .left ((Primrec.ofNat Pair).comp₂ (Primrec.fst.comp₂ .right)))
      (Primrec.snd.comp₂ .right))

theorem log_pr : Primrec₂ log := best_pr.comp .id .snd

variable {b : Box} {q : Pair} {n : ℕ} {x : ℝ}

theorem trial_sound (h : (trial (b,n) q).Valid) :
    b.Valid ∧ ∀ x, (norm b).Contains x → 0 < x ∧
      (trial (b,n) q).Contains (Real.log x) := by
  classical
  have ht : (lower (b,n) q).pos ∧ (upper (b,n) q).pos := of_decide_eq_true h
  have hle : (expQ (subQ q.1 q.2) n).Valid := ((Bool.and_eq_true _ _).mp ht.1.1).2
  have hue : (expQ (addQ q.1 q.2) n).Valid := ((Bool.and_eq_true _ _).mp ht.2.1).1
  refine ⟨((Bool.and_eq_true _ _).mp ht.1.1).1,fun x hx => ?_⟩
  have hl := (hx.add (((Box.pt_contains _).exp hle).neg)).positive ht.1
  have hu := (((Box.pt_contains _).exp hue).add hx.neg).positive ht.2
  rw [sub_val] at hl
  rw [add_val] at hu
  have hx' : 0 < x := by linarith [Real.exp_pos (val q.1 - val q.2)]
  refine ⟨hx', ?_⟩
  change |Real.log x - val q.1| ≤ val q.2
  have hl' := (Real.lt_log_iff_exp_lt hx').mpr
    (show Real.exp (val q.1 - val q.2) < x by linarith)
  have hu' := (Real.log_lt_iff_lt_exp hx').mpr
    (show x < Real.exp (val q.1 + val q.2) by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem best_trial (p : Input) (n : ℕ) (h : (best p n).Valid) :
    ∃ q, best p n = trial p q := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    change (better _ (best p n)).Valid at h
    change ∃ q, better (trial p (ofNat Pair n)) (best p n) = trial p q
    unfold better at h ⊢
    split
    · exact ⟨_, rfl⟩
    · rename_i hk
      rw [ite_eq_right hk] at h
      exact ih h

theorem log_sound (hv : (log b n).Valid) :
    b.Valid ∧ ∀ x, (norm b).Contains x → 0 < x ∧ (log b n).Contains (Real.log x) := by
  obtain ⟨q,hq⟩ := best_trial (b,n) n hv
  unfold log at hv ⊢
  rw [hq] at hv ⊢
  exact trial_sound hv

theorem contains_norm (h : b.Contains x) : (norm b).Contains x := by
  unfold Box.Contains norm
  simp only [abs_val]
  exact h.trans (le_abs_self _)



private theorem prefer_left (a b : Box) (ha : a.Valid) :
    (better a b).Valid ∧ val (better a b).2.1 ≤ val a.2.1 := by
  unfold better
  split
  · exact ⟨ha,le_rfl⟩
  · rename_i h
    have hn := fun v => h ⟨ha,v⟩
    exact ⟨of_not_not (fun h => hn (.inl h)),le_of_not_gt (fun h => hn (.inr ((ltQ_iff _ _).mpr h)))⟩

private theorem prefer_right (a b : Box) (hb : b.Valid) :
    (better a b).Valid ∧ val (better a b).2.1 ≤ val b.2.1 := by
  unfold better
  split
  · rename_i h
    exact ⟨h.1,((ltQ_iff _ _).mp (h.2.resolve_left (not_not.mpr hb))).le⟩
  · exact ⟨hb,le_rfl⟩

theorem best_le (p : Input) (ht : (trial p q).Valid) (hn : encode q < n) :
    (best p n).Valid ∧ val (best p n).2.1 ≤ val q.2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with h|h
    · subst n
      change (better (trial p (ofNat Pair (encode q))) (best p (encode q))).Valid ∧
        val (better (trial p (ofNat Pair (encode q))) (best p (encode q))).2.1 ≤ _
      rw [ofNat_encode]
      exact prefer_left _ _ ht
    · obtain ⟨hb,hv⟩ := ih h
      obtain ⟨h1,h2⟩ := prefer_right (trial p (ofNat Pair n)) _ hb
      exact ⟨h1,h2.trans hv⟩

variable {α : Type} {l : Filter α} {A : α → Box} {N : α → ℕ}

theorem norm_converges (ha : Box.Converges A l x) : Box.Converges (fun i => norm (A i)) l x :=
  ⟨ha.center, by simpa [norm] using ha.radius.abs, ha.good⟩

theorem trial_eventually (ha : Box.Converges A l x) (hn : Tendsto N l atTop)
    (hx : 0 < x) (hq : |Real.log x - val q.1| < val q.2) :
    ∀ᶠ i in l, (trial (A i,N i) q).Valid := by
  classical
  have he (r : QCode) : Box.Converges (fun i => expQ r (N i)) l (Real.exp (val r)) :=
    (Box.const_converges r).exp hn
  have h1 : 0 < x + -Real.exp (val (subQ q.1 q.2)) := by
    rw [← sub_eq_add_neg,sub_pos,sub_val,← Real.lt_log_iff_exp_lt hx]
    linarith [(abs_lt.mp hq).1]
  have h2 : 0 < Real.exp (val (addQ q.1 q.2)) + -x := by
    rw [← sub_eq_add_neg,sub_pos,add_val,← Real.log_lt_iff_lt_exp hx]
    linarith [(abs_lt.mp hq).2]
  have hl := ((norm_converges ha).add (he _).neg).positive h1
  have hu := ((he _).add (norm_converges ha).neg).positive h2
  filter_upwards [hl,hu] with i hi hj
  exact decide_eq_true ⟨hi,hj⟩

theorem small_eventually (ha : Box.Converges A l x) (hn : Tendsto N l atTop)
    (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (log (A i) (N i)).Valid ∧ val (log (A i) (N i)).2.1 < ε := by
  obtain ⟨r,hr,hr'⟩ := rational_between hε
  obtain ⟨c,hc,hc'⟩ := rational_between (show Real.log x - val r < Real.log x + val r by linarith)
  have hq : |Real.log x - val c| < val r := by rw [abs_lt]; constructor <;> linarith
  filter_upwards [trial_eventually ha hn hx (q := (c,r)) hq,
    hn.eventually (eventually_gt_atTop (encode (c,r)))] with i hi hj
  obtain ⟨hv,hle⟩ := best_le _ hi hj
  exact ⟨hv,hle.trans_lt hr'⟩

theorem log_converges (ha : Box.Converges A l x) (hn : Tendsto N l atTop)
    (hx : 0 < x) : Box.Converges (fun i => log (A i) (N i)) l (Real.log x) := by
  have hg := (small_eventually ha hn hx zero_lt_one).mono fun _ hi => hi.1
  have hc : ∀ᶠ i in l, |Real.log (val (A i).1) - val (log (A i) (N i)).1| ≤
      val (log (A i) (N i)).2.1 := by
    filter_upwards [hg] with i hi
    exact ((log_sound hi).2 _ (by simp [Box.Contains,norm])).2
  have hr : Tendsto (fun i => val (log (A i) (N i)).2.1) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc,small_eventually ha hn hx hε] with i hi hj
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ((abs_nonneg _).trans hi)]
    exact hj.2
  have hlog := ha.center.log hx.ne'
  refine ⟨?_, hr, hg⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hlog.sub hr)
    (by simpa only [add_zero] using hlog.add hr)
  · filter_upwards [hc] with i hi
    linarith [(abs_le.mp hi).2]
  · filter_upwards [hc] with i hi
    linarith [(abs_le.mp hi).1]

end LogBall

end Rates
