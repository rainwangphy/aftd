import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013PrescribedWindows
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013CalibratedResidual

/-!
# op_3013_crowded_marker_reduction

Topic: automata   Node: 2b73b2cda9f6

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See backward.md and experiments 86112 and 86185.

For the late-marker case, 300000n admissible factors force a positive first wait at A=n−4E on one polarity with a matching hit within L before A+e. For any of the prescribed k−2 offsets C, both polarities must occur at least k times after P+C in a window of length at most the age of that match at A+e, where P is the first release, E=16·2^(m−2v), k=2^floor(v/3) and L=1+floor(E/2^k).
-/

namespace GateWidth.Crowd
open GateWidth.Anchor GateWidth.Horizon GateWidth.Tower
open scoped Classical
variable {α : Type}
set_option maxHeartbeats 2000000

def present (F : α → Prop) (w : List α) (B L : ℕ) :=
  ∃ q, ∃ h : q < w.length, B ≤ q ∧ q < B+L ∧ F w[q]

def push (f : ℕ → α → ℕ) (t : α → ℕ) (n d E A L : ℕ) (F : α → Prop) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → 0 < e → e ≤ E →
    present F w (A-L) L → present F w (A+e-L) L

lemma move (f : ℕ → α → ℕ) (t : α → ℕ) (n d E A L : ℕ) (F : α → Prop)
    (room : d+1+E+L ≤ A) (an : A ≤ n) (ep : 0 < E) :
    Forces f n d (E+1) (push f t n d E A L F) := by
  let mask := fun (_ q : ℕ) (z : α) => A-L ≤ q ∧ q < A ∧ F z
  have scan := op_3013_shifted_masks f t n d (d+1) E (fun _ => True) mask (fun _ => 0)
  refine scan.mono le_rfl ?_
  rintro w hit e r D ready pos small ⟨q,hq,lo,hi,on⟩
  have init : First w (fun _ => True) (d+1) (d+1) := ⟨le_rfl,by omega,trivial,by intros; omega⟩
  obtain ⟨p,j,_,⟨_,_,hj,goal⟩,_⟩ := hit e r D ready _ 0 e init rfl pos small
    (by omega) (by omega) (by omega) (by omega)
    ⟨q,by omega,by omega,hq,lo,by omega,on⟩
  change A-L ≤ j ∧ j < A ∧ F w[j+(0+e)] at goal
  exact ⟨_,hj,by omega,by omega,goal.2.2⟩

variable {f : ℕ → α → ℕ} {t : α → ℕ} {F G : α → Prop}
    {w : List α} {n d E k A L B P S e r D X i j : ℕ}

lemma extend {u : ℕ} (h : First w G i j) (_l : u ≤ i) :
    amount G w u j ≤ amount G w u i := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨inrange,hit⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp inrange).1,?_⟩,hit⟩
  obtain ⟨ha,yes⟩ := hit
  exact lt_of_not_ge fun ge => h.prior a ha ge (Finset.mem_Ico.mp inrange).2 yes

lemma gather (chk : Horizon.checked f F G n d A B k w) (ready : Ready f t w n d e r D)
    (spare : k+1 ≤ d-r) (left : d+e ≤ A) (room : A+B+k+1 ≤ n) (ec : e < B)
    (le : 4*L ≤ e) (_pos : 0 < L)
    (ap : A < P) (src : First w F A P) (near : P < A+L)
    (far : present G w (A+B+2*L) L) :
    ∀ S, ∀ hs : S < w.length, S ≤ A+e → A+e ≤ S+L → F w[S] →
      k ≤ amount G w (P+B) (P+B+(A+e-S)) := by
  rintro S hs sz sl bit
  obtain ⟨q,hq,lo,hi,yes⟩ := far
  obtain ⟨T,tq,first⟩ := find_first w G (P+B+(A+e-S)) q (by omega) hq yes
  have lt := first.lt
  have gt := first.le
  let Y := T-(P+B)
  have yt : P+B+Y=T := by unfold Y; omega
  have goal : ∃ h : P+B+Y < w.length, G w[P+B+Y] := by rw [yt]; exact ⟨lt,first.hit⟩
  obtain ⟨ht,g⟩ := goal
  apply le_trans _ (extend first (by omega : P+B ≤ P+B+(A+e-S)))
  rw [←yt]
  exact Horizon.forceCount chk ready spare left room ec ap src (by omega)
    (S:=S) (by omega) sz hs bit ht g

def site (A L : ℕ) (C : ℕ → ℕ) (i : ℕ) :=
  if i=0 then A-L else if i=1 then A else A+C (i-2)+2*L

def polar (F : α → Prop) (b : ℕ) : α → Prop :=
  if b=0 then F else fun a => ¬F a

def dense (w : List α) (F : α → Prop) (A e k L : ℕ) (C : ℕ → ℕ) : Prop :=
  ∃ b < 2, ∃ P, A < P ∧ P < A+L ∧ First w (polar F b) A P ∧
    present (polar F b) w (A+e-L) L ∧
    ∀ S, ∀ hs : S < w.length, S ≤ A+e → A+e ≤ S+L → polar F b w[S] →
      ∀ i, i+2 < k → ∀ g < 2, k ≤ amount (polar F g) w (P+C i) (P+C i+(A+e-S))

def checks (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E k A L : ℕ)
    (C : ℕ → ℕ) (w : List α) :=
  ∀ b < 2, push f t n d E A L (polar F b) w ∧
    ∀ i < k, ∀ g < 2, Horizon.checked f (polar F b) (polar F g) n d A (C i) k w

lemma buy (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E k A L : ℕ)
    (C : ℕ → ℕ) (room : d+1+E+L ≤ A) (an : A ≤ n) (ep : 0 < E)
    (price : ∀ i, C i ≤ 3*E) :
    Forces f n d (2*((E+1)+k*(2*(18*E*k)))) (checks f t F n d E k A L C) := by
  apply Forces.ranged 2 ((E+1)+k*(2*(18*E*k)))
    (fun b w => push f t n d E A L (polar F b) w ∧
      ∀ i < k, ∀ g < 2, Horizon.checked f (polar F b) (polar F g) n d A (C i) k w)
  intro b _
  refine (move f t n d E A L (polar F b) room an ep).joint ?_
  refine Forces.ranged k (2*(18*E*k)) (fun i w =>
    ∀ g < 2, Horizon.checked f (polar F b) (polar F g) n d A (C i) k w) ?_
  intro i _
  refine Forces.ranged 2 (18*E*k)
    (fun g => Horizon.checked f (polar F b) (polar F g) n d A (C i) k) ?_
  intro g _
  refine (Horizon.budget f (polar F b) (polar F g) n d A (C i) k).mono ?_ (fun _ h => h)
  have := Nat.mul_le_mul_right k (price i)
  ring_nf at this ⊢
  omega

lemma has (m : Backward.mixed F w B L) (b : ℕ) :
    ∃ q, First w (polar F b) B q ∧ q < B+L := by
  unfold polar
  split
  · exact m.1
  exact m.2

lemma has' (m : Backward.mixed F w B L) (b : ℕ) :
    present (polar F b) w B L := by
  obtain ⟨q,h,lt⟩ := has m b
  exact ⟨q,h.lt,h.le,lt,h.hit⟩

lemma useAll {C : ℕ → ℕ} (ok : checks f t F n d E k A L C w)
    (ready : Ready f t w n d e r D) (spare : k+1 ≤ d-r) (left : d+e ≤ A)
    (room : A+3*E+k+1 ≤ n) (ee : e ≤ E) (le : 4*L ≤ e) (lp : 0 < L)
    (kc : 3 ≤ k) (price : ∀ i, E < C i ∧ C i ≤ 3*E)
    (mixed : ∀ i < k, Backward.mixed F w (site A L C i) L) :
    dense w F A e k L C := by
  have len := ready.len
  have aw : A < w.length := by omega
  have choose : ∃ b < 2, ¬polar F b w[A] := by
    by_cases h : F w[A]
    · exact ⟨1,by decide,by simpa [polar]⟩
    exact ⟨0,by decide,h⟩
  obtain ⟨b,b2,miss⟩ := choose
  have init : Backward.mixed F w A L := by simpa [site] using mixed 1 (by omega)
  obtain ⟨P,src,near⟩ := has init b
  have ap : A < P := lt_of_le_of_ne src.le (by rintro rfl; exact miss src.hit)
  have prior : Backward.mixed F w (A-L) L := mixed 0 (by omega)
  refine ⟨b,b2,P,ap,near,src,(ok b b2).1 e r D ready (by omega) ee (has' prior b),?_⟩
  intro S hs sz sl bit i ik g g2
  have far : Backward.mixed F w (A+C i+2*L) L := by
    simpa [site] using mixed (i+2) ik
  have := price i
  exact gather ((ok b b2).2 i (by omega) g g2) ready spare left (by omega) (by omega)
    le lp ap src near (has' far g) S hs sz sl bit

def bound (m v : ℕ) := 16*cap m v
def start (n m v : ℕ) := n-4*bound m v
def dist (m v : ℕ) (χ : ℕ → ℕ → ℕ) (i : ℕ) :=
  bound m v + 1 + χ v i % bound m v

variable {m v : ℕ}

lemma sizes (lo : d+1+2^m ≤ n) (hv : 128 ≤ v) (high : 8*v < m) :
    let E := bound m v
    let k := Backward.depth v
    let L := Backward.spanSize m v
    6 ≤ k ∧ 8*k ≤ E ∧ 1 ≤ L ∧ 16*L ≤ E ∧ d+1+32*E ≤ n := by
  have kp : 2^6 ≤ Backward.depth v :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 6 ≤ v/3)
  have kl : Backward.depth v ≤ cap m v :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega : v/3 ≤ m-2*v)
  have upper : 32*(16*cap m v) ≤ 2^m := by
    unfold cap
    rw [←Nat.mul_assoc,show 32*16=2^9 by decide,←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have pow : 64 ≤ 2^Backward.depth v :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 6 ≤ Backward.depth v)
  have div : 16*cap m v / 2^Backward.depth v ≤ (16*cap m v)/64 :=
    Nat.div_le_div_left pow (by decide)
  have nn := Nat.zero_le (16*cap m v / 2^Backward.depth v)
  dsimp only [bound,Backward.spanSize]
  omega

lemma price (m v : ℕ) (χ : ℕ → ℕ → ℕ) (i : ℕ) :
    bound m v < dist m v χ i ∧ dist m v χ i ≤ 3*bound m v := by
  have pos : 0 < bound m v := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have := Nat.mod_lt (χ v i) pos
  unfold dist
  omega

def box (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (χ : ℕ → ℕ → ℕ) (w : List α) :=
  128 ≤ v → 8*v < m →
    checks f t (mark t d (base m v)) n d (bound m v) (Backward.depth v) (start n m v)
      (Backward.spanSize m v) (dist m v χ) w

lemma buyBox (f : ℕ → α → ℕ) (t : α → ℕ) (n d m v : ℕ) (χ : ℕ → ℕ → ℕ)
    (lo : d+1+2^m ≤ n) :
    Forces f n d (1216*Packed.fee m v) (box f t n d m v χ) := by
  by_cases good : 128 ≤ v ∧ 8*v < m
  swap
  · exact Forces.pure fun _ a b => False.elim (good ⟨a,b⟩)
  obtain ⟨hk,ke,lp,le,room⟩ := sizes lo good.1 good.2
  have pay := buy f t (mark t d (base m v)) n d (bound m v) (Backward.depth v)
    (start n m v) (Backward.spanSize m v) (dist m v χ)
    (by unfold start; omega) (by unfold start; omega) (by omega) (fun i => (price m v χ i).2)
  refine pay.mono ?_ (fun _ h _ _ => h)
  have fee : Backward.depth v * Backward.depth v * cap m v ≤ Packed.fee m v := by
    unfold Backward.depth cap Packed.fee
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have fl : Backward.depth v * Backward.depth v * bound m v ≤ 16*Packed.fee m v := by
    unfold bound
    convert Nat.mul_le_mul_left 16 fee using 1
    ring
  have p : bound m v ≤ Backward.depth v * Backward.depth v * bound m v := by
    have h1 := Nat.mul_le_mul_right (bound m v)
      (show 1 ≤ Backward.depth v * Backward.depth v from Nat.mul_pos (by omega) (by omega))
    simpa using h1
  have hi : 1 ≤ bound m v := by omega
  clear le ke lp hk room fee
  ring_nf at p fl ⊢
  omega

lemma funds {j : ℕ} (huge : 2^32 ≤ j) (small : j ≤ 8*Nat.log 2 m)
    (vv : 8*v < j) (rel : j=m-Nat.log 2 (d-r)) (pos : r < d) :
    Backward.depth v+1 ≤ d-r := by
  have ll : 8 ≤ Nat.log 2 m := by omega
  have mult (u : ℕ) (ge : 8 ≤ u) : 16*u ≤ 2^u := by
    induction u,ge using Nat.le_induction with
    | base => decide
    | succ u ge ih => rw [pow_succ]; omega
  have mm : m ≠ 0 := by omega
  have jm := (mult _ ll).trans (Nat.pow_log_le_self 2 mm)
  have z : Backward.depth v < 2^Nat.log 2 (d-r) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega : v/3 < Nat.log 2 (d-r))
  exact le_trans z (Nat.pow_log_le_self 2 (by omega))

def crowded (t : α → ℕ) (w : List α) (n d e r : ℕ) (χ : ℕ → ℕ → ℕ) :=
  let m := Nat.log 2 (n-(d+1))
  ∃ v, 128 ≤ v ∧ 8*v < m-Nat.log 2 (d-r) ∧
    4*cap m v ≤ e ∧ e < bound m v ∧ d-r < 3*Backward.spanSize m v ∧
    dense w (mark t d (base m v)) (start n m v) e (Backward.depth v)
      (Backward.spanSize m v) (dist m v χ)

end GateWidth.Crowd

open GateWidth GateWidth.Crowd GateWidth.Tower in
theorem op_3013_crowded_marker_reduction {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d : ℕ) (χ : ℕ → ℕ → ℕ) :
    Forces f n d (300000*n) (fun w =>
      ∀ e r D, Ready f t w n d e r D → r < d →
        ∀ ht : n+D < w.length, r ≤ t w[n+D] → t w[n+D] ≤ d →
        Tower.late t w n d e r → crowded t w n d e r χ) := by
  let m := Nat.log 2 (n-(d+1))
  by_cases dim : n-(d+1)=0
  · refine Forces.pure ?_
    intro w e r D ready pos ht low high h
    unfold Tower.late at h
    simp [dim] at h
  have lo : 2^m ≤ n-(d+1) := Nat.pow_log_le_self 2 dim
  let cuts := fun v => site (start n m v) (Backward.spanSize m v) (Crowd.dist m v χ)
  have first := op_3013_prescribed_windows f t n d cuts
  have more := Forces.budget (m+1) (fun v => 1216*Packed.fee m v)
    (fun v => box f t n d m v χ) (fun v _ => buyBox f t n d m v χ (by omega))
  refine (first.joint more).mono ?_ ?_
  · rw [← Finset.mul_sum]
    have := Packed.sum_fee m
    omega
  rintro w ⟨early,later⟩ e r D ready pos ht low high hx
  let j := m-Nat.log 2 (d-r)
  obtain ⟨huge,small,v,hv,vj,x,bot,top,miss,_⟩ := hx
  change 2^32 ≤ j at huge
  change j ≤ 8*Nat.log 2 m at small
  change 8*v < j at vj
  change d-r < base m v at x
  change 4*cap m v ≤ e at bot
  change e < bound m v at top
  have vm : 8*v < m := by unfold j at vj; omega
  obtain ⟨hk,ke,lp,le,room⟩ := sizes (n:=n) (d:=d) (m:=m) (by omega) hv vm
  have spare := funds (d:=d) (r:=r) huge small vj rfl pos
  have eq : bound m v=16*cap m v := rfl
  have he : n+e < w.length := by have := ready.len; omega
  have hit : mark t d (base m v) w[n+D] := ⟨by omega,high⟩
  obtain ⟨thin,windows⟩ := early v hv vm e r D ready top.le (by omega) he (miss he) ht hit
  refine ⟨v,hv,vj,bot,top,thin,?_⟩
  change dense w (mark t d (base m v)) (start n m v) e (Backward.depth v) (Backward.spanSize m v) (Crowd.dist m v χ)
  have test := later v (by omega) hv vm
  have sa : start n m v + 4*bound m v=n := by unfold start; omega
  refine useAll test ready spare (by omega) (by omega) top.le (by omega) lp (by omega)
    (price m v χ) ?_
  intro i ik
  have rang : start n m v-Backward.spanSize m v ≤ cuts v i ∧
      cuts v i ≤ start n m v+3*bound m v+2*Backward.spanSize m v := by
    have := price m v χ (i-2)
    unfold cuts site
    split_ifs <;> omega
  have step : 6*bound m v ≤ Backward.depth v*bound m v := Nat.mul_le_mul_right _ hk
  apply windows i ik
  · omega
  change n ≤ cuts v i + Backward.depth v * bound m v
  omega
