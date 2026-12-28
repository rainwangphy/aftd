import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ThreeTimerTrail
import AFTD.Kb.Tcs.Op3013ReverseTrio
import AFTD.Kb.Tcs.Op3013FoldSchedule
import AFTD.Kb.Tcs.Op3013TimerRealization
import AFTD.Kb.Tcs.Op3013TimerClock
import AFTD.Kb.Tcs.Op3013PhaseEncodedClock
import AFTD.Kb.Tcs.Op3013AlternatingGapConcentration
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013FoldPositions

/-!
# op_3013_three_timer_exclusion

Topic: automata   Node: c16857ad7ee2

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245. Three sliding timers and phase encoding. See the OP-3013 campaign fold.md and experiments 87618, 87672, 87684. Uses the reserve and growth bounds of op_3013_timer_parameters.

For a terminal grid [A,R) of length 3E with R=n−6B−1, assume the phase, timer and growth inequalities in the statement. At most 192E admissible factors exclude every ready word with 6B+1<e≤E and d−r≥9B+2 whose chosen Boolean predicate is true at n+D and false at the final letter n+e. Arbitrary intervening letters are allowed.
-/

namespace GateWidth.Fold

open GateWidth.Alternate GateWidth.PhaseTest Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {α : Type} {A B K R T G E m n d C h : ℕ} {z : ℕ → Bool}
    {σ : ℕ → ℕ → Bool → ℕ} {a : ℕ → ℕ → ℕ} {b : α → Bool} {w : List α}

lemma startEach (tr : Trio m G C σ) (wide : 4*m ≤ C*m)
    (run : Trail σ (bits b w) R T m C A a) (rk : R=A+K*B)
    (hit : ∃ p, R ≤ p ∧ p < T-m ∧ bits b w p=true) (hh : h < 3) :
    ∃ c, Coupling (fun s l => σ h s (b l)) w A B K R T m C 4 c ∧
      loss (bits b w) (a h) m A T ≤ loss (bits b w) (c 0) m A T := by
  have first (j : ℕ) (jk : j ≤ K) : ∃ p, ∃ x, A+j*B ≤ p ∧ p < T-m ∧
      bits b w p=true ∧ x < 3*m ∧ a h (p+1)=σ h (m+x) true ∧
      ∀ i, A+j*B ≤ i → i < p → bits b w i=false := by
    have ex : ∃ i, A+j*B ≤ i ∧ i < T-m ∧ bits b w i=true := by
      obtain ⟨p,rp,pt,zp⟩ := hit
      have := Nat.mul_le_mul_right B jk
      exact ⟨p,by omega,pt,zp⟩
    obtain ⟨l,r,hp⟩ := Nat.find_spec ex
    obtain ⟨x,xm,ax⟩ := run.label h hh (Nat.find ex) (by omega) (by omega) hp
    refine ⟨Nat.find ex,x,l,r,hp,xm,ax,?_⟩
    intro i lo hi
    apply Bool.eq_false_iff.mpr
    intro atI
    exact Nat.find_min ex hi ⟨lo,by omega,atI⟩
  choose! p x px using first
  let c (j i : ℕ) := if i ≤ p j then m+x j else a h i
  refine ⟨c,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro j jk
      obtain ⟨l,r,hp,xm,ax,blank⟩ := px j jk.le
      constructor
      · intro i iq it
        unfold c
        split
        · omega
        exact run.good h hh i (by omega) it
      intro i iw iq it
      have next : bits b w i=b w[i] := by simp [bits,iw]
      change c j (i+1)=σ h (c j i) (b w[i])
      rw [←next]
      rcases lt_trichotomy i (p j) with lt|eq|gt
      · simp only [c,if_pos lt.le,if_pos (show i+1 ≤ p j by omega),blank i iq lt,
          tr.wait h hh _ xm]
      · simp only [eq,c,hp,if_pos le_rfl,if_neg (show ¬p j + 1 ≤ p j by omega),ax]
      simp only [c,if_neg gt.not_ge,if_neg (show ¬i+1≤p j by omega)]
      exact run.step h hh i (by omega) it
    · intro j jk
      obtain ⟨l,_,_,xm,_⟩ := px j jk.le
      unfold c
      rw [if_pos l]
      omega
    · intro j jk i qi it
      by_cases hold : i ≤ p (j+1)
      · left
        simp [c,hold]
      right
      obtain ⟨lo,_,hit',_⟩ := px (j+1) jk
      have order : p j ≤ p (j+1) := by
        by_contra! lt
        rw [Nat.succ_mul] at lo
        have miss := (px j jk.le).2.2.2.2.2 _ (by omega) lt
        rw [hit'] at miss
        contradiction
      simp only [c,if_neg hold,if_neg (show ¬i ≤ p j by omega)]
    · intro j jk i lo hi
      have := (px j jk.le).2.1
      simp only [c,if_neg (show ¬i ≤ p j by omega)]
      exact run.finalHot h hh _ lo hi
    intro j jk
    have := (px j jk.le).2.1
    simp only [c,if_neg (show ¬T ≤ p j by omega)]
    exact run.finish h hh
  apply Finset.card_le_card
  intro i hi
  obtain ⟨inI,hit'|cold⟩ := mem_filter.mp hi
  · exact mem_filter.mpr ⟨inI,Or.inl hit'⟩
  refine mem_filter.mpr ⟨inI,Or.inr ?_⟩
  unfold c
  split <;> omega

lemma priceTrail (run : Trail σ z R T m C A a) (rt : R ≤ T) :
    R-A ≤ loss z (a 0) m A T + loss z (a 1) m A T + loss z (a 2) m A T := by
  let I (h : ℕ) := (Ico A T).filter fun i => z i=true ∨ m ≤ a h i
  have all : Ico A R ⊆ (I 0 ∪ I 1) ∪ I 2 := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    have base : i ∈ Ico A T := mem_Ico.mpr ⟨l,by omega⟩
    rcases run.charge i l r with hit|⟨h,hh,cold⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨base,Or.inl hit⟩)
    have present : i ∈ I h := mem_filter.mpr ⟨base,Or.inr cold⟩
    interval_cases h
    · exact mem_union_left _ (mem_union_left _ present)
    · exact mem_union_left _ (mem_union_right _ present)
    exact mem_union_right _ present
  have le := card_le_card all
  rw [Nat.card_Ico] at le
  exact le.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

def test (b : α → Bool) (f : ℕ → α → ℕ) (t : α → ℕ) (σ : ℕ → ℕ → Bool → ℕ)
    (n d A B K R E m C h : ℕ) (w : List α) : Prop :=
  ∀ e r D, Ready f t w n d e r D → 6*B+1 < e → e ≤ E → 8*B+1 ≤ d-r →
    ∀ hu : n+e<w.length, b w[n+e]=false →
    (∀ i, ∀ hi : i < w.length, R+e-3*B ≤ i → i < R+e → b w[i] = false) ∧
    ∀ c, Coupling (fun s l => σ h s (b l)) w A B K R (R+e-2*B) m C 4 c →
      loss (bits b w) (c 0) m A (R+e-2*B) < e

end GateWidth.Fold

open GateWidth GateWidth.Fold GateWidth.Alternate in

theorem op_3013_three_timer_exclusion {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (b : α → Bool) (n d A B K R E m G C : ℕ)
    (hf : ∀ q y, q+1 ≤ f q y) (md : 3 ∣ m) (mp : 0 < m) (mb : m ∣ B)
    (da : d+m < A) (bp : 0 < B) (rk : R=A+K*B) (rn : R+6*B+1=n)
    (sp : m+K*(C*m) ≤ 6*B) (lo : d+E ≤ R) (ke : 3*E=K*B) (gb : G+m≤B)
    (gl : 30*m^4 ≤ G) (cc : 3*G+6*m ≤ C*m) (big : 8*3^(12*E/G) < m/3) :
    Forces f n d (192*E) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 6*B+1 < e → e ≤ E → 9*B+2 ≤ d-r →
      ∀ hu : n+e < w.length, b w[n+e]=false →
      ∀ hw : n+D < w.length, b w[n+D]=true → False) := by
  by_cases ep : 0 < E
  swap
  · exact Forces.pure fun w e r D _ _ _ => False.elim (by omega)
  obtain ⟨P,pr⟩ := op_3013_fold_schedule m G mp md gl
  have build (h : ℕ) (hh : h < 3) :=
    op_3013_timer_realization m G C mp md gl cc (P h) (pr.1 h hh)
  choose! σ rs using build
  have tr := op_3013_reverse_trio m G C mp md P pr σ rs
  have each (h : ℕ) (hh : h < 3) :
      Forces f n d (K*(4*(2*B))+(E+1)*20) (Fold.test b f t σ n d A B K R E m C h) :=
    op_3013_timer_clock f t b (fun s l => σ h s (b l)) n d A B K R E m C 4 hf
      (by intro j l jm bl; rw [bl]; exact tr.hot _ hh _ jm) mp mb da bp rk rn sp lo
  refine (Forces.ranged 3 _ _ each).mono ?_ ?_
  · rw [show K*(4*(2*B))=8*(K*B) by ring]
    omega
  intro w pool e r D ready be el spare hu miss hw pulse
  let T := R+e-2*B
  let z := bits b w
  have eqn := ready.eqn
  have len := ready.len
  have clean := (pool 0 (by decide) e r D ready be el (by omega) hu miss).1
  have gap (i : ℕ) (it : i<T) (low : T-(G+m) ≤ i) : z i=false := by
    have iw : i<w.length := by unfold T at it; omega
    rw [show z i=b w[i] by simp [z,bits,iw]]
    apply clean <;> unfold T at * <;> omega
  have big' : 8*3^(3*(T-A)/G) < m/3 := by
    have le := Nat.div_le_div_right (c:=G) (by unfold T; omega : 3*(T-A) ≤ 12*E)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) big
  have zp : z (n+D)=true := by simpa [z,bits,hw] using pulse
  have gp : 0 < G := lt_of_lt_of_le (by positivity) gl
  obtain ⟨a,run⟩ := op_3013_three_timer_trail σ z A R T m G C tr mp gp (by omega) big'
    (by omega) ⟨n+D,by omega,by unfold T; omega,zp⟩ gap
  have small (h : ℕ) (hh : h<3) : PhaseTest.loss z (a h) m A T < e := by
    obtain ⟨c,hc,le⟩ := startEach tr (by omega) run rk
      ⟨n+D,by omega,by unfold T; omega,zp⟩ hh
    exact le.trans_lt ((pool h hh e r D ready be el (by omega) hu miss).2 c hc)
  have sum := priceTrail run (by unfold T; omega)
  have h0 := small 0 (by decide)
  have h1 := small 1 (by decide)
  have h2 := small 2 (by decide)
  omega
