import Scalar.AnalyticBall

/-!
# Uniform enclosure and sign search for elementary expressions

The search works from the finite code. The soundness theorem tests every
denominator in the original expression, even in a canceled subexpression.
The convergence theorem allows the input interval to shrink at any rate.
-/

namespace Scalar.Numeric
open Set Filter

def ops (p : Box × ℕ) : Expr.Ops Box :=
  ⟨fun k ↦ Box.pt (natQ k), p.1, Box.add, fun x y ↦ Box.add x (Box.neg y), Box.mul,
    fun x y ↦ Box.mul x (Box.inv y), fun x ↦ Box.sin x p.2, fun x ↦ Box.exp x p.2⟩

def enclose (a : ℕ) (x : Box) (n : ℕ) : Box :=
  (ops (x,n)).run a

theorem ops_pr : Expr.Ops.Uniform ops := by
  open Box in
    exact ⟨pt_pr.comp₂ (natQ_pr.comp₂ .right), .fst,
      add_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd),
      add_pr.comp (Primrec.fst.comp .snd) (neg_pr.comp (Primrec.snd.comp .snd)),
      mul_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd),
      mul_pr.comp (Primrec.fst.comp .snd) (inv_pr.comp (Primrec.snd.comp .snd)),
      sin_pr.comp₂ .right (Primrec.snd.comp₂ .left),
      exp_pr.comp₂ .right (Primrec.snd.comp₂ .left)⟩

theorem enclose_pr : Primrec fun p : ℕ × Box × ℕ ↦ enclose p.1 p.2.1 p.2.2 :=
  (Expr.Ops.uniform_run ops_pr).comp .snd .fst

theorem enclosure_sound (a : Expr) {x : ℝ} {q : Box} {n : ℕ}
    (hx : q.Contains x) (hv : (enclose a.code q n).Valid) :
    a.Defined x ∧ (enclose a.code q n).Contains (a.eval x) := by
  simp only [enclose, Expr.Ops.run_code] at hv ⊢
  induction a with
  | nat k =>
    exact ⟨trivial, by simpa [Expr.fold,Expr.eval,ops] using Box.pt_contains (natQ k)⟩
  | var => exact ⟨trivial,hx⟩
  | add a b ia ib =>
    simp only [Expr.fold,ops,Box.Valid,Box.add,Bool.and_eq_true] at hv
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.add (ib hv.2).2⟩
  | sub a b ia ib =>
    simp only [Expr.fold,ops,Box.Valid,Box.add,Box.neg,Bool.and_eq_true] at hv
    rw [Expr.eval,sub_eq_add_neg]
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.add (ib hv.2).2.neg⟩
  | mul a b ia ib =>
    simp only [Expr.fold,ops,Box.Valid,Box.mul,Bool.and_eq_true] at hv
    exact ⟨⟨(ia hv.1).1,(ib hv.2).1⟩,(ia hv.1).2.mul (ib hv.2).2⟩
  | div a b ia ib =>
    simp only [Expr.fold,ops,Box.Valid,Box.mul,Bool.and_eq_true] at hv
    have hbi : (Box.inv (b.fold (ops (q,n)))).Valid := hv.2
    have hb : (b.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hbi |>.1
    obtain ⟨hne,hin⟩ := (ib hb).2.inv hbi
    rw [Expr.eval,div_eq_mul_inv]
    exact ⟨⟨(ia hv.1).1,(ib hb).1,hne⟩,(ia hv.1).2.mul hin⟩
  | sin a ia =>
    have h : (a.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hv |>.1
    exact ⟨(ia h).1,(ia h).2.sin (n := n) hv⟩
  | exp a ia =>
    have h : (a.fold (ops (q,n))).Valid := (Bool.and_eq_true _ _).mp hv |>.1
    exact ⟨(ia h).1,(ia h).2.exp (n := n) hv⟩

theorem enclosure_converges {α : Type} {l : Filter α} {a : Expr} {x : ℝ}
    {q : α → Box} {N : α → ℕ} (hx : Box.Converges q l x)
    (hn : Tendsto N l atTop) (ha : a.Defined x) :
    Box.Converges (fun i ↦ enclose a.code (q i) (N i)) l (a.eval x) := by
  simp only [enclose, Expr.Ops.run_code]
  induction a with
  | nat k =>
    simpa [Expr.fold,Expr.eval,ops] using (Box.const_converges (l := l) (natQ k))
  | var => exact hx
  | add a b ia ib => exact (ia ha.1).add (ib ha.2)
  | sub a b ia ib =>
    rw [Expr.eval,sub_eq_add_neg]
    exact (ia ha.1).add (ib ha.2).neg
  | mul a b ia ib => exact (ia ha.1).mul (ib ha.2)
  | div a b ia ib =>
    rw [Expr.eval,div_eq_mul_inv]
    exact (ia ha.1).mul ((ib ha.2.1).inv ha.2.2)
  | sin a ia => exact (ia ha).sin hn
  | exp a ia => exact (ia ha).exp hn

def Box.pos (b : Box) : Prop := b.Valid ∧ ltQ b.2.1 b.1
def Box.negSign (b : Box) : Prop := b.Valid ∧ ltQ b.2.1 (negQ b.1)

theorem Box.pos_pr : PrimrecPred Box.pos :=
  (Primrec.eq.comp (Primrec.snd.comp .snd) (.const true)).and
    (ltQ_pr.comp (Primrec.fst.comp .snd) .fst)

theorem Box.negSign_pr : PrimrecPred Box.negSign :=
  (Primrec.eq.comp (Primrec.snd.comp .snd) (.const true)).and
    (ltQ_pr.comp (Primrec.fst.comp .snd) (negQ_pr.comp .fst))

theorem Box.Contains.positive {b : Box} {x : ℝ} (hx : b.Contains x) (hp : b.pos) : 0 < x := by
  have hi := (ltQ_iff _ _).mp hp.2
  linarith [(abs_le.mp hx).1]

theorem Box.Contains.negative {b : Box} {x : ℝ} (hx : b.Contains x) (hp : b.negSign) : x < 0 := by
  have hi := (ltQ_iff _ _).mp hp.2
  rw [neg_val] at hi
  linarith [(abs_le.mp hx).2]

theorem Box.Converges.positive {α : Type} {l : Filter α} {b : α → Box} {x : ℝ}
    (h : Box.Converges b l x) (hx : 0 < x) : ∀ᶠ i in l, (b i).pos := by
  filter_upwards [h.good,h.radius.eventually_lt_const (half_pos hx),
    h.center.eventually_const_lt (half_lt_self hx)] with i hv hr hc
  exact ⟨hv,(ltQ_iff _ _).mpr (hr.trans hc)⟩

theorem Box.Converges.negative {α : Type} {l : Filter α} {b : α → Box} {x : ℝ}
    (h : Box.Converges b l x) (hx : x < 0) : ∀ᶠ i in l, (b i).negSign :=
  h.neg.positive (neg_pos.mpr hx)

def sample (a : ℕ) (q : QCode) (n : ℕ) := enclose a (Box.pt q) n

theorem sample_pr : Primrec fun p : ℕ × QCode × ℕ ↦ sample p.1 p.2.1 p.2.2 := by
  let f (p : ℕ × QCode × ℕ) : ℕ × Box × ℕ := (p.1,Box.pt p.2.1,p.2.2)
  have hf : Primrec f := Primrec.fst.pair ((Box.pt_pr.comp (Primrec.fst.comp .snd)).pair
    (Primrec.snd.comp .snd))
  exact (enclose_pr.comp hf).of_eq (fun _ ↦ rfl)

theorem sample_converges {a : Expr} {q : QCode} (h : a.Defined (val q)) :
    Box.Converges (sample a.code q) atTop (a.eval (val q)) :=
  enclosure_converges (Box.const_converges q) tendsto_id h

def signTests : SignTests where
  pos a q n := (sample a q n).pos
  neg a q n := (sample a q n).negSign
  primPos := Box.pos_pr.comp sample_pr
  primNeg := Box.negSign_pr.comp sample_pr
  pos_iff a q := by
    constructor
    · rintro ⟨n,h⟩
      obtain ⟨hd,hc⟩ := enclosure_sound a (n := n) (Box.pt_contains q) h.1
      exact ⟨hd,hc.positive h⟩
    · rintro ⟨hd,hp⟩
      exact ((sample_converges hd).positive hp).exists
  neg_iff a q := by
    constructor
    · rintro ⟨n,h⟩
      obtain ⟨hd,hc⟩ := enclosure_sound a (n := n) (Box.pt_contains q) h.1
      exact ⟨hd,hc.negative h⟩
    · rintro ⟨hd,hp⟩
      exact ((sample_converges hd).negative hp).exists

end Scalar.Numeric
