import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013SlopeContraction
import AFTD.Kb.Tcs.Op3013PostJumpDensity
import AFTD.Kb.Tcs.Op3013BackwardGapCover
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_staggered_crossing

Topic: automata   Node: ce2f5bd2469d

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See backward.md and experiment 86266.

For a decreasing jump of denominator a, prescribe k gate spacings H(W,i) independently at each nominal site W. An additional (38+18k)(n−X+E+1) admissible factors beyond the slope contraction make the gap L=v−s of the contracting pair avoid every interval [H,aH] at W=v−e. The result covers both polarities with the usual adjacent-tie exclusion.
-/

namespace GateWidth.Stagger
open GateWidth.Horizon GateWidth.Anchor GateWidth.Backward
open scoped Classical
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F : α → Prop}
variable {w : List α} {n d e r D A W p q R s v a B h δ E X : ℕ}
set_option maxHeartbeats 2200000

def tests (f : ℕ → α → ℕ) (F : α → Prop) (n d A W j : ℕ) (w : List α) :=
  ∀ i<3, ∀ b<3, (Clock.mk f F F n d A W (max 1 (j+i-1)) b 0).tested w

lemma buy (f : ℕ → α → ℕ) (F : α → Prop) (n d A W j : ℕ) :
    Forces f n d 9 (tests f F n d A W j) := by
  exact Forces.ranged 3 (3*1)
    (fun i w => ∀ b<3, (Clock.mk f F F n d A W (max 1 (j+i-1)) b 0).tested w)
    fun i _ => Forces.ranged 3 1
      (fun b => (Clock.mk f F F n d A W (max 1 (j+i-1)) b 0).tested)
      fun b _ => Clock.pay (Clock.mk f F F n d A W (max 1 (j+i-1)) b 0)

lemma discharge {g : Clock α} {u : ℕ} (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D)
    (spare : 2 ≤ g.d-r) (ord : g.k=0) (status : g.atQ w u g.W)
    (last : First w g.G u (g.W+e)) (tested : g.tested w) : False := by
  have zero : amount g.G w u (g.W+e) = g.k := by
    rw [ord,amount,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨ran,hi,good⟩ := Finset.mem_filter.mp hi
    exact last.prior i hi (Finset.mem_Ico.mp ran).1 (Finset.mem_Ico.mp ran).2 good
  have out := g.ordinal ok status last.le last.lt last.hit zero
  exact g.finish ok ready (by omega) out (tested ok)

lemma offset {j : ℕ} (checks : tests f F n d A W j w)
    (ready : Ready f t w n d e r D) (spare : 2 ≤ d-r) (left : d+δ+1 ≤ A)
    (right : W+3 ≤ n) (order : A < W)
    (init : A < p) (first : First w F A p) (le : δ ≤ j) (near : j ≤ δ+1)
    (second : First w F (p+δ) R) (last : First w F (R+(W-A)) (W+e)) : False := by
  have hf := ready.hf
  have len := ready.len
  have lead := last.le
  have lo := second.le
  by_cases no : δ=0
  · have rp : R=p := le_antisymm
      (le_of_not_gt fun lt => second.prior p first.lt (by omega) lt first.hit) (by omega)
    subst R
    let b := if (p-A)%2=0 then 1 else 0
    have hb : b<3 := by unfold b; split <;> omega
    let g := Clock.mk f F F n d A W 1 b 0
    have ok : g.Ok := by constructor <;> dsimp [g,Clock.V] <;> first | exact hf | omega
    have step := g.counting ok (g.front ok ready) first
    have u : g.bit (p-g.A)≠min g.b 1 := by
      dsimp [g,Clock.bit,b]
      split_ifs <;> omega
    rw [if_neg u] at step
    have walk := g.walk ok step (j:=p+(W-A)) (by omega) (by omega)
      (by dsimp [g]; omega) (by dsimp [g,Clock.V]; omega)
      (by dsimp [g]; omega) (by dsimp [g]; omega)
    rw [show g.A+1+(p+(W-A))-(p+1)=g.W by dsimp [g]; omega] at walk
    have test := checks 0 (by decide) b hb
    rw [show max 1 (j+0-1)=1 by omega] at test
    exact discharge ok ready spare rfl walk last test
  obtain ⟨c,hc,b,hb,low,jump,pass⟩ := Horizon.choose_bit init lo
  let g := Clock.mk f F F n d A W (δ+c) b 0
  have ok : g.Ok := by constructor <;> dsimp [g,Clock.V] <;> first | exact hf | omega
  have next : First w F (p+(δ+c)) R :=
    ⟨low,second.lt,second.hit,fun i hi ih ie => second.prior i hi (by omega) ie⟩
  have walk := g.transfer ok ready first next jump pass (by dsimp [g]; omega)
  let i := δ+c+1-j
  have test := checks i (by unfold i; omega) b hb
  rw [show max 1 (j+i-1)=δ+c by unfold i; omega] at test
  exact discharge ok ready spare rfl walk last test

lemma land {j : ℕ} (checks : tests f F n d (W-h) W j w)
    (hit : First w F s s) (dj : δ ≤ j) (jd : j ≤ δ+1)
    (ready : Ready f t w n d e r D) (spare : 2 ≤ d-r)
    (left : d+δ+1 ≤ W-h) (right : W+3 ≤ n)
    (earlier : First w F (s-e) p) (prior : First w F (s+1) v)
    (target : v=W+e) (pl : W < p+h) (length : s+h ≤ v)
    (low : s < p+δ+h) (high : p+δ ≤ s) : False := by
  have fst : First w F (W-h) p :=
    ⟨by omega,earlier.lt,earlier.hit,fun i hi l u => earlier.prior i hi (by omega) u⟩
  obtain ⟨R,rs,second⟩ := find_first w F (p+δ) s high hit.lt hit.hit
  have rl := second.le
  have last : First w F (R+(W-(W-h))) (W+e) := by
    rw [←target]
    exact ⟨by omega,prior.lt,prior.hit,fun i hi l u => prior.prior i hi (by omega) u⟩
  exact offset checks ready spare left right (by omega) (by omega) fst dj jd second last

lemma adjust (pos : 0 < a) (gap : s<v) (es : e ≤ s)
    (pq : p ≤ q) (qs : q ≤ s) (start : s < p+(B-(s-e))/a)
    (stop : q+(B-(v-e))/a ≤ v) (short : a*(q-p)<v-s)
    (alt : q+(B-(v-e))/a ≤ s ∨ v=s+1) :
    ∃ δ, δ ≤ (B-(v-e))/a ∧ (B-(v-e))/a ≤ δ+1 ∧ q+δ ≤ s ∧
      a*(s-(p+δ)) < v-s := by
  let j := (B-(v-e))/a
  by_cases h : q+j ≤ s
  · refine ⟨j,le_rfl,Nat.le_succ _,h,?_⟩
    have drop := quotient_drop (p:=p) (q:=s-j) pos (by omega : s-e < v-e) start
      (by unfold j at *; omega)
    rwa [show s-j-p=s-(p+j) by omega, show v-e-(s-e)=v-s by omega] at drop
  have adj : v=s+1 := alt.resolve_left h
  exact ⟨s-q,by unfold j at *; omega,by omega,by omega,by
    rwa [show s-(p+(s-q))=q-p by omega]⟩

lemma gap_rule (checks : tests f F n d ((v-e)-h) (v-e) ((B-(v-e))/a) w)
    (basic : probes f F n d (v-e) ((B-(v-e))/a) 1 w)
    (ready : Ready f t w n d e r D) (spare : 2 ≤ d-r) (pos : 0 < a)
    (left : d+2+2*(n-X+E) ≤ n) (x : X ≤ s) (small : e ≤ E)
    (space : v+3 ≤ n+e) (bn : B ≤ n) (hit : First w F s s) (nextHit : First w F (s+1) v)
    (early : First w F (s-e) p) (late : First w F (v-e) q)
    (pq : p ≤ q) (qs : q ≤ s) (start : s < p+(B-(s-e))/a)
    (stop : q+(B-(v-e))/a ≤ v) (short : a*(q-p)<v-s)
    (lo : h ≤ v-s) (hi : v-s ≤ a*h) : False := by
  have gap := nextHit.le
  have we := late.le
  have cap : (B-(v-e))/a ≤ n-(v-e) := (Nat.div_le_self _ _).trans (by omega)
  have alt : q+(B-(v-e))/a ≤ s ∨ v=s+1 := by
    by_contra! fail
    exact noLanding basic ready spare (by omega) (by omega) late nextHit
      (by omega) qs (by omega) cap fail.1 stop
  obtain ⟨δ,dj,jd,qd,near⟩ := adjust pos (by omega) (by omega) pq qs start stop short alt
  have hh : s-(p+δ) < h := lt_of_mul_lt_mul_left (near.trans_le hi) (Nat.zero_le a)
  exact land checks hit dj jd ready spare (by omega) (by omega) early nextHit
    (by omega) (by omega) (by omega) (by omega) (by omega)

def family (f : ℕ → α → ℕ) (F : α → Prop) (n d X E B a k : ℕ)
    (H : ℕ → ℕ → ℕ) (w : List α) :=
  ∀ u<n-X+E+1, let W := n-u
    probes f F n d W ((B-W)/a) 1 w ∧
    ∀ i<k, tests f F n d (W-H W i) W ((B-W)/a) w

lemma budget (f : ℕ → α → ℕ) (F : α → Prop) (n d X E B a k : ℕ)
    (H : ℕ → ℕ → ℕ) :
    Forces f n d ((n-X+E+1)*(19+k*9)) (family f F n d X E B a k H) := by
  refine Forces.ranged (n-X+E+1) (19+k*9) (fun u w =>
    probes f F n d (n-u) ((B-(n-u))/a) 1 w ∧
      ∀ i<k, tests f F n d ((n-u)-H (n-u) i) (n-u) ((B-(n-u))/a) w) ?_
  intro u _
  exact (Backward.price _ _ _ _ _ _ _).joint (Forces.ranged k 9
    (fun i => tests f F n d ((n-u)-H (n-u) i) (n-u) ((B-(n-u))/a))
    (fun _ _ => buy _ _ _ _ _ _ _))

end GateWidth.Stagger

open GateWidth GateWidth.Stagger GateWidth.Anchor in
theorem op_3013_staggered_crossing {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F : α → Prop) (n d E a X B k : ℕ) (H : ℕ → ℕ → ℕ)
    (pos : 0 < a) (cut : X+E+(a+1)*(E+1) ≤ B) (bn : B+E+3 ≤ n)
    (room : d+2+2*(n-X+E) ≤ n) :
    Forces f n d ((76+18*k)*(n-X+E+1)+16*(E+1)) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → 3 ≤ d-r →
      ∀ he : n+e < w.length, ¬F w[n+e] →
      ∀ ht : n+D < w.length, F w[n+D] →
      ∀ G : α → Prop, G=F ∨ G=(fun b => ¬F b) →
      (∀ h : B-a*(e+1) < w.length, ∀ h' : B-a*(e+1)+1 < w.length,
        ¬(G w[B-a*(e+1)] ∧ G w[B-a*(e+1)+1])) →
      ∃ s v p q, X ≤ s ∧ s < v ∧ v < B+2*e ∧
        First w G s s ∧ First w G (s+1) v ∧
        First w G (s-e) p ∧ First w G (v-e) q ∧
        p ≤ q ∧ q ≤ s ∧ s < p+(B-(s-e))/a ∧ q+(B-(v-e))/a ≤ v ∧
        a*(q-p) < v-s ∧ ∀ i<k, v-s < H (v-e) i ∨ a*H (v-e) i < v-s) := by
  have base := op_3013_slope_contraction f t F n d E a X B pos cut (by omega) room
  have both := (Stagger.budget f F n d X E B a k H).joint
    (Stagger.budget f (fun z => ¬ F z) n d X E B a k H)
  refine (base.joint both).mono (by exact le_of_eq (by ring)) ?_
  rintro w ⟨step,yes,no⟩ e r D ready small spare he miss ht bit G pol sep
  obtain ⟨s,v,p,q,x,gap,lim,hit,nextHit,early,late,pq,qs,start,stop,short⟩ :=
    step e r D ready small spare he miss ht bit G pol sep
  refine ⟨s,v,p,q,x,gap,lim,hit,nextHit,early,late,pq,qs,start,stop,short,?_⟩
  have check : family f G n d X E B a k H w := by
    rcases pol with rfl | rfl
    · exact yes
    · exact no
  have rule := check (n-(v-e)) (by omega)
  dsimp only at rule
  rw [show n-(n-(v-e))=v-e by omega] at rule
  intro i ik
  by_contra! bad
  exact gap_rule (rule.2 i ik) rule.1 ready (by omega) pos room x small (by omega)
    (by omega) hit nextHit early late pq qs start stop short bad.1 bad.2
