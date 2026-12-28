import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_unanchored_gap_rule

Topic: automata   Node: c29bd0c07e8a

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover after op_3013_late_marker_reduction. Refines the two-visit experiment 85423 with a capped count and timeout.

For any letter predicate and any positive L with d+2+2E≤n, at most 16(E+1) admissible factors force the following for Ready words with e≤E, 3L≤d−r, a hit at n+D and a miss at n+e. The first hit u at or after n is at least n+L. The first hit p at or after J=u−e lies strictly before n and the delay p−J exceeds u−n.
-/

namespace GateWidth.Twin
open GateWidth.Anchor
variable {α : Type}
set_option maxHeartbeats 2000000

/-- The L upper states before the sink store a capped count of misses at J. Mode
0 or 1 jumps on the corresponding parity at a hit before saturation.
Mode 2 jumps at the L-th miss. Mode 3 always passes a hit. -/
structure Meter (α : Type) where
  f : ℕ → α → ℕ
  F : α → Prop
  n : ℕ
  d : ℕ
  J : ℕ
  L : ℕ
  b : ℕ
  k : ℕ

namespace Meter
variable (a : Meter α)
def Z := a.n-a.J
def E := a.n-a.L-1
def pos (i : ℕ) := if i=0 then a.J else a.E + min a.L i
def readout (q : ℕ) := min a.L (q-a.E)

noncomputable def proc (i : ℕ) (z : α) : ℕ := by
  classical
  exact if a.F z then
      if a.b<2 ∧ i<a.L ∧ i%2=a.b then a.J+1+i-a.Z-a.k else a.J+1
    else if a.b=2 ∧ i+1=a.L then a.J+a.L-a.Z
    else a.pos (i+1)

noncomputable def step (q : ℕ) (z : α) : ℕ :=
  if q<a.d then (if a.f q z=q+1 then q+1 else a.n)
  else if q=a.n then a.n
  else if q=a.J ∨ a.E<q then a.proc (a.readout q) z
  else if q<a.E then q+1 else a.d-a.L-1

def lang : Language α := {w : List α | w.foldl a.step 0 ≠ a.d}

structure Ok : Prop where
  pos : 0<a.L
  fit : a.L<a.d
  small : 3*a.L≤a.Z
  lo : a.d+2+a.Z≤a.J
  jn : a.J≤a.n
  up : ∀ q z, q+1≤a.f q z
  bit : a.k≤1

lemma room (ok : a.Ok) : 0<a.L ∧ a.L<a.d ∧ 3*a.L≤a.Z ∧ a.d+2+a.Z≤a.J ∧
    a.J+a.Z=a.n ∧ a.E+a.L+1=a.n ∧ a.J<a.E ∧ a.k≤1 := by
  rcases ok with ⟨h,f,s,l,o,_,b⟩
  unfold E Z at *
  omega

def good (q : ℕ) := (a.d<q ∧ q≤a.J+1) ∨ (a.E<q ∧ q≤a.n)

lemma goodProc (ok : a.Ok) (i : ℕ) (z : α) : a.good (a.proc i z) := by
  have := a.room ok
  unfold good proc pos
  split_ifs <;> omega

lemma bounds (ok : a.Ok) (q : ℕ) (z : α) (_ : q≤a.n) : a.step q z ≤ a.n := by
  have := a.room ok
  have p := a.goodProc ok (a.readout q) z
  unfold good at p
  unfold step
  split_ifs <;> omega

def tracks (q r : ℕ) := a.n<r ∨ q=a.n ∨ (q=r ∧ q≤a.d) ∨
    (a.d<q ∧ q≤a.E ∧ q≤r) ∨ (a.E<q ∧ a.J≤r) ∨ (q<a.d ∧ a.n+1+q≤r+a.d)

lemma keep (ok : a.Ok) (q r : ℕ) (z : α) (h : a.tracks q r) :
    a.tracks (a.step q z) (a.f r z) := by
  have := a.room ok
  have p := a.goodProc ok (a.readout q) z
  have g := ok.up r z
  unfold good at p
  unfold tracks at *
  unfold step
  by_cases l : q<a.d
  · rw [if_pos l]
    by_cases t : q=r
    · subst q; split <;> omega
    split <;> omega
  rw [if_neg l]
  split_ifs <;> omega

lemma safe (ok : a.Ok) : admissible a.f a.n a.d a.lang := by
  have sm := small a.step {q | q ≠ a.d} a.n (a.bounds ok)
  refine ⟨sm.1,sm.2,?_⟩
  have track (w : List α) : a.tracks (w.foldl a.step 0) (w.foldl a.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩))
    | append_singleton w z ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact a.keep ok _ _ _ ih
  intro w live ne
  change w.foldl a.step 0 ≠ a.d
  have h := track w
  have := a.room ok
  unfold tracks at h
  omega

def atQ (w : List α) (i q : ℕ) : Prop := (w.take i).foldl a.step 0=q
variable {w : List α} {i j q e r D : ℕ} {t : α → ℕ}

lemma one (h : a.atQ w i q) (hi : i<w.length) :
    a.atQ w (i+1) (a.step q w[i]) := by
  unfold atQ at *
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,h]
  rfl

lemma front (ok : a.Ok) (ready : Ready a.f t w a.n a.d e r D) : a.atQ w a.J a.J := by
  have := a.room ok
  have len := ready.len
  apply segment w a.step (fun i => i) 0 a.J rfl (by omega) (by omega)
  intro i _ hi hi'
  unfold step
  by_cases low : i<a.d
  · rw [if_pos low,if_pos (ready.pre i hi' low)]
  split_ifs <;> omega

lemma walk (ok : a.Ok) (h : a.atQ w i q) (le : i≤j) (hw : j≤w.length)
    (start : a.d<q) (stop : q+j-i≤a.E) (avoid : q+j≤a.J+i ∨ a.J<q) :
    a.atQ w j (q+j-i) := by
  apply segment w a.step (fun k => q+k-i) i j (by simpa [atQ] using h) le hw
  intro k ik kj hk
  unfold step
  have := a.room ok
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  omega

lemma slot (ok : a.Ok) (i : ℕ) (z : α) :
    a.step (a.pos i) z=a.proc (min a.L i) z := by
  have := a.room ok
  have read : a.readout (a.pos i)=min a.L i := by unfold pos readout; split <;> omega
  unfold step
  rw [if_neg (by unfold pos; split <;> omega),if_neg (by unfold pos; split <;> omega),if_pos (by unfold pos; split <;> omega),read]

lemma count (ok : a.Ok) (h : a.atQ w i a.J) (le : i≤j) (hw : j≤w.length)
    (miss : ∀ k, ∀ hk : k<w.length, i≤k → k<j → ¬a.F w[k])
    (mode : a.b=2 → j-i<a.L) :
    a.atQ w j (a.pos (j-i)) := by
  have := a.room ok
  apply segment w a.step (fun k => a.pos (k-i)) i j (by simpa [pos,atQ] using h) le hw
  intro k ik kj hk
  rw [a.slot ok]
  unfold proc
  rw [if_neg (miss k hk ik kj),if_neg (by omega)]
  by_cases eq : k-i<a.L
  · rw [min_eq_right eq.le,show k-i+1=k+1-i by omega]
  rw [min_eq_left (by omega : a.L ≤ k-i)]
  unfold pos
  rw [if_neg (by omega),if_neg (by omega),min_eq_left (by omega : a.L ≤ a.L+1),min_eq_left (by omega : a.L ≤ k+1-i)]

lemma finish (ok : a.Ok) (ready : Ready a.f t w a.n a.d e r D)
    (spare : a.L<a.d-r) (h : a.atQ w (a.J+e+1) (a.J+1)) : w ∉ a.lang := by
  have := a.room ok
  have len := ready.len
  have eq := ready.eqn
  have hr := ready.hr
  have top := a.walk ok h (j:=a.E+e) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show a.J+1+(a.E+e)-(a.J+e+1)=a.E by omega] at top
  have out := a.one top (by omega)
  unfold step at out
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)] at out
  have last : (w.take w.length).foldl a.step 0 = a.d+w.length-w.length := by
    apply segment w a.step (fun k => a.d+k-w.length) (a.E+e+1) w.length ?_ (by omega) le_rfl
    · intro i ik _ hi
      have := ready.tail i hi (by omega)
      have unit := ready.ht w[i] (a.d+i-w.length) (by omega) (by omega)
      unfold step
      rw [if_pos (by omega),if_pos unit]
      omega
    · rw [show a.d+(a.E+e+1)-w.length=a.d-a.L-1 by omega]
      exact out
  rw [List.take_length,Nat.add_sub_cancel] at last
  exact fun h => h last

lemma pass (ok : a.Ok) (ready : Ready a.f t w a.n a.d e r D)
    (spare : a.L<a.d-r) (h : a.atQ w i a.J) (l : First w a.F i j)
    (timed : j=a.J+e) (mode : a.b=2 → j-i<a.L)
    (free : a.b<2 → j-i<a.L → (j-i)%2≠a.b) : w ∉ a.lang := by
  have := a.room ok
  have endWait := a.count ok h l.le l.lt.le l.prior mode
  have out := a.one endWait l.lt
  rw [a.slot ok] at out
  unfold proc at out
  rw [if_pos l.hit,if_neg (by omega),timed] at out
  exact a.finish ok ready spare out

end Meter
end GateWidth.Twin

namespace GateWidth.Twin
open GateWidth.Anchor
variable {α : Type}
set_option maxHeartbeats 3000000
namespace Meter
variable (a : Meter α) {w : List α} {p u e r D : ℕ} {t : α → ℕ}

lemma shortWait (ok : a.Ok) (ready : Ready a.f t w a.n a.d e r D)
    (spare : a.L<a.d-r) (l : First w a.F a.J p) (short : p-a.J<a.L)
    (nextHit : First w a.F (a.n+a.k) u) (timed : u=a.J+e)
    (b : a.b=(p-a.J)%2) (different : u-(a.n+a.k)<a.L → (u-(a.n+a.k))%2≠a.b) :
    w ∉ a.lang := by
  have := a.room ok
  have jp := l.le
  have fix := nextHit.le
  have uw := nextHit.lt
  have first := a.count ok (a.front ok ready) l.le l.lt.le l.prior (by omega)
  have hop := a.one first l.lt
  rw [a.slot ok,min_eq_right short.le] at hop
  unfold proc at hop
  rw [if_pos l.hit,if_pos (by omega)] at hop
  have back := a.walk ok hop (j:=a.n+a.k) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show a.J+1+(p-a.J)-a.Z-a.k+(a.n+a.k)-(p+1)=a.J by omega] at back
  exact a.pass ok ready spare back nextHit timed (by omega) (fun _ => different)

lemma timeout (ok : a.Ok) (ready : Ready a.f t w a.n a.d e r D)
    (spare : a.L<a.d-r) (l : First w a.F a.J p) (long : a.L≤p-a.J)
    (nextHit : First w a.F a.n u) (timed : u=a.J+e)
    (b : a.b=2) (short : u-a.n<a.L) : w ∉ a.lang := by
  have := a.room ok
  have jp := l.le
  have pw := l.lt
  have fix := nextHit.le
  have uw := nextHit.lt
  have first := a.count ok (a.front ok ready) (j:=a.J+a.L-1) (by omega) (by omega)
    (fun k hk jk kl => l.prior k hk jk (by omega)) (by omega)
  have hop := a.one first (by omega)
  rw [a.slot ok] at hop
  unfold proc at hop
  rw [if_neg (l.prior _ _ (by omega) (by omega)),if_pos (by omega)] at hop
  have back := a.walk ok hop (j:=a.n) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show a.J+a.L-a.Z+a.n-(a.J+a.L-1+1)=a.J by omega] at back
  exact a.pass ok ready spare back nextHit timed (by omega) (by omega)
end Meter

def tested (a : Meter α) (w : List α) := a.Ok → w ∈ a.lang

lemma test (a : Meter α) : Forces a.f a.n a.d 1 (tested a) := by
  classical
  by_cases o : a.Ok
  · exact ⟨{a.lang},by simp,by simpa using a.safe o,fun _ h _ => h _ (by simp)⟩
  exact Forces.pure fun _ h => False.elim (o h)

def family (f : ℕ → α → ℕ) (F : α → Prop) (n d J L : ℕ) (w : List α) :=
  (∀ b<4, ∀ k<2, tested ⟨f,F,n,d,J,L,b,k⟩ w) ∧
  tested ⟨f,F,n,d,J,1,2,0⟩ w ∧
  Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,n-J,2⟩ w ∧
  (∀ k<3, ∀ b<2, Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,n-J+k-1,b⟩ w)

lemma build (f : ℕ → α → ℕ) (F : α → Prop) (n d J L : ℕ) :
    Forces f n d 16 (family f F n d J L) := by
  have a := Forces.ranged 4 (2*1)
    (fun b w => ∀ k<2, tested ⟨f,F,n,d,J,L,b,k⟩ w)
    (fun b _ => Forces.ranged 2 1 (fun k => tested ⟨f,F,n,d,J,L,b,k⟩)
      (fun k _ => test ⟨f,F,n,d,J,L,b,k⟩))
  have z := test (Meter.mk f F n d J 1 2 0)
  have c := Anchor.test (Plan.mk f (fun _ => True) F n d (d+1) J (n-J) 2)
  have u := Forces.ranged 3 (2*1)
    (fun k w => ∀ b<2, Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,n-J+k-1,b⟩ w)
    (fun k _ => Forces.ranged 2 1 (fun b => Anchor.tested ⟨f,fun _ => True,F,n,d,d+1,J,n-J+k-1,b⟩)
      (fun b _ => Anchor.test ⟨f,fun _ => True,F,n,d,d+1,J,n-J+k-1,b⟩))
  exact (a.joint (z.joint (c.joint u))).mono (by decide) fun _ h => h

end GateWidth.Twin

namespace GateWidth.Twin
open GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {F : α → Prop} {t : α → ℕ}
variable {n d J L e r D p u : ℕ} {w : List α}
set_option maxHeartbeats 3000000

lemma forces_gap (all : family f F n d J L w)
    (ready : Ready f t w n d e r D) (lp : 1≤L) (spare : L<d-r)
    (space : J+3*L≤n) (lo : d+2+(n-J)≤J)
    (nextHit : First w F n u) (l : First w F J p) (timed : u=J+e)
    (hu : n+e<w.length) (miss : ¬F w[n+e]) :
    n+L≤u ∧ u-n<p-J ∧ p<n := by
  have jp := l.le
  have pw := l.lt
  have nu := nextHit.le
  have uw := nextHit.lt
  have eq := ready.eqn
  have hf := ready.hf
  have hd := ready.hd
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  have val (b k : ℕ) (hk : k≤1) : (Meter.mk f F n d J L b k).Ok := by
    constructor <;> dsimp [Meter.Z] <;> first | exact hf | omega
  have pn : p<n := by
    by_contra! bad
    have pt : p=u := by
      rcases lt_trichotomy p u with a|a|a
      · exact False.elim (nextHit.prior p pw bad a l.hit)
      · exact a
      exact False.elim (l.prior u uw (by omega) a nextHit.hit)
    let g := Meter.mk f F n d J L 3 0
    have ok : g.Ok := val 3 0 (by omega)
    exact g.pass ok ready spare (g.front ok ready) l (by dsimp [g]; omega)
      (by dsimp [g]; omega) (by dsimp [g]; omega) (all.1 3 (by decide) 0 (by decide) ok)
  have h : n<u := by
    by_contra! early
    have ne : u=n := by omega
    by_cases eqp : p=J
    · let g := Plan.mk f (fun _ => True) F n d (d+1) J (n-J) 2
      have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
      have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
      have atn : p+g.n-g.J=u := by dsimp [g]; omega
      exact g.cross ok ready (by dsimp [g]; omega) rfl l (by dsimp [g]; omega)
        (by omega) (by simpa only [atn] using nextHit.hit) hu miss first (all.2.2.1 ok)
    let g := Meter.mk f F n d J 1 2 0
    have ok : g.Ok := by constructor <;> dsimp [g,Meter.Z] <;> first | exact hf | omega
    exact g.timeout ok ready (by dsimp [g]; omega) l (by dsimp [g]; omega) nextHit
      timed rfl (by dsimp [g]; omega) (all.2.1 ok)
  have gap : u-n<p-J := by
    by_contra! close
    let k := if (u-n-(p-J))%2 ≠ (p-J)%2 then 1 else
        if n+(p-J)<u then 2 else 0
    have kk : k<3 := by unfold k; split_ifs <;> omega
    let δ := n-J+k-1
    have prop : n≤p+δ ∧ p+δ≤u ∧ (u-(p+δ))%2≠(p-J)%2 ∧
        1≤δ ∧ d+1+δ≤J := by
      unfold δ k
      split_ifs <;> omega
    have fin : First w F (p+δ) u :=
      ⟨by omega,uw,nextHit.hit,fun i hi a b => nextHit.prior i hi (by omega) b⟩
    let g := Plan.mk f (fun _ => True) F n d (d+1) J δ ((p-J)%2)
    have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
    have first := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) l
    exact g.two ok ready (by dsimp [g]; omega) (by dsimp [g]; omega) l fin rfl
      prop.2.2.1 timed first (all.2.2.2 k kk _ (by omega) ok)
  refine ⟨?_,gap,pn⟩
  by_contra! small
  by_cases long : L≤p-J
  · let g := Meter.mk f F n d J L 2 0
    have ok : g.Ok := val 2 0 (by decide)
    exact g.timeout ok ready spare l long nextHit timed rfl (by dsimp [g]; omega)
      (all.1 2 (by decide) 0 (by decide) ok)
  let k : ℕ := if (u-n)%2=(p-J)%2 then 1 else 0
  have ks : k≤1 := by unfold k; split <;> omega
  have fin : First w F (n+k) u :=
    ⟨by omega,uw,nextHit.hit,fun i hi a b => nextHit.prior i hi (by omega) b⟩
  let g := Meter.mk f F n d J L ((p-J)%2) k
  have ok : g.Ok := val _ _ ks
  exact g.shortWait ok ready spare l (by dsimp [g]; omega) fin timed rfl
    (by dsimp [g,k]; split <;> omega) (all.1 _ (by omega) k (by omega) ok)

end GateWidth.Twin

open GateWidth GateWidth.Anchor in
theorem op_3013_unanchored_gap_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F : α → Prop) (n d E L : ℕ) (lp : 1≤L) (room : d+2+2*E≤n) :
    Forces f n d (16*(E+1)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e≤E → 3*L≤d-r →
      ∀ he : n+e<w.length, ¬F w[n+e] →
      ∀ ht : n+D<w.length, F w[n+D] →
      ∃ u p, First w F n u ∧ First w F (u-e) p ∧ n+L≤u ∧
        u-n<p-(u-e) ∧ p<n) := by
  have pay := Forces.ranged (E+1) 16 (fun i => Twin.family f F n d (n-i) L)
    (fun i _ => Twin.build f F n d (n-i) L)
  refine pay.mono (by omega) ?_
  intro w tests e r D ready small spare he miss ht hit
  have eq := ready.eqn
  have rd := ready.hr
  obtain ⟨u,ut,first⟩ := find_first w F n (n+D) (by omega) ht hit
  have nu := first.le
  obtain ⟨p,pu,second⟩ := find_first w F (u-e) u (by omega) first.lt first.hit
  have check := tests (n-(u-e)) (by omega)
  rw [show n-(n-(u-e))=u-e by omega] at check
  exact ⟨u,p,first,second,Twin.forces_gap check ready lp (by omega)
    (by omega) (by omega) first second (by omega) he miss⟩
