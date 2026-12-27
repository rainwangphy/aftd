import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailPayment
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix

/-!
# condorcet_clock_private_tail

Topic: social_choice   Node: 3226d00903df

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, experiment 77904, state/campaigns/condorcet_four_tools/clock_tail.md. Existing comparison for condorcet_clock_private_drift.

The private clock drift is nonnegative when the sum of the private ready product difference and common relative readiness is at most 1/200000, at most 1/5 with retained fast mass at most 6/25, or satisfies the remaining-credit test in the statement with retained fast mass at least 6/25. The hypotheses include positive tick at most 10⁻¹² and the specified update and inactivity constraints.
-/

namespace ClockTail
open ClockEcho ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

lemma gain_bound (w : ℝ) (wl : 0 ≤ w) (wh : w ≤ 21/50) : K w ≤ 2*J w := by
  have test (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      let s := u+v
      let x := (s-21/50*u)*s
      let y := x-v*(999/1000*s-461/1000*u)
      0 ≤ 2*(4*(x^2+x*y+y^2)-56/25*s^4)-(x^2+2*x*y+3*y^2) := by
    dsimp only
    ring_nf
    positivity
  have e := test (50/21*w) (1-50/21*w) (by linarith) (by linarith)
  simp only [show 50/21*w+(1-50/21*w) = 1 by ring] at e
  unfold K J cap ClockQuad.H
  dsimp only
  linarith only [e]

lemma low_gain (p L I M Y w : ℝ) (yl : 58/100 ≤ Y) (yh : Y ≤ 1)
    (wl : 0 ≤ w) (wu : w ≤ 6/25) (ew : w = p*L) (pp : 0 < p) (inv : floorP ≤ 1/p)
    (past : (1-Y)/4 ≤ L-Y*I-M) :
    K w/5 ≤ K w*(cap w/p)+J w*(L-I-M/Y) := by
  obtain ⟨jp,tk,_⟩ := gains w wl (by unfold ClockQuad.H; linarith)
  have kp : 0 ≤ K w := le_trans (by unfold transfer; positivity) tk
  have s := (short_controls w wl wu).1
  have e := past_credit Y I M L p w yl yh wl wu ew pp inv past
  have f : 2007/2000 ≤ 1/p := le_trans (by norm_num [floorP,room,ClockQuad.β]) inv
  have d : w*(1/p) = L := by rw [ew]; field_simp
  have cp : 1/5 ≤ cap w := by
    have a : 3/7 ≤ 1-w/ClockQuad.H := by unfold ClockQuad.H; linarith
    have b : 1/2 ≤ 999/1000-461/1000*w/ClockQuad.H := by unfold ClockQuad.H; linarith
    unfold cap
    linarith only [mul_le_mul a b (by norm_num) (by linarith)]
  rw [div_eq_mul_one_div (cap w)]
  have t := mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr f)
  linarith only [t,mul_le_mul_of_nonneg_left e jp,congrArg (J w*·) d,
    mul_le_mul_of_nonneg_left cp kp,kp]

lemma high_gain (p L W I M Y D w : ℝ) (B : Bool)
    (wl : 6/25 ≤ w) (wh : w ≤ 21/50) (ew : w = p*L) (pp : 0 < p)
    (sat : p*(W-delta B) = ClockQuad.β-cut B)
    (nn : 0 ≤ D) (post : 5/3*D ≤ W-L-Y*(58/100)^3+14/1000000)
    (charged : I + M/Y - gamma B*L + 1/50000 ≤ gain B*(Y*(58/100)^3-delta B)) :
    K w*D ≤ K w*(cap w/p)+J w*(L-I-M/Y) := by
  obtain ⟨jp,tk,_⟩ := gains w (by linarith) wh
  have kg := gain_bound w (by linarith) wh
  have gn : 0 ≤ gain B := by cases B <;> norm_num [gain]
  have kl : 6/5 ≤ gain B := by cases B <;> norm_num [gain]
  have gu : gain B ≤ 11/8 := by cases B <;> norm_num [gain]
  have u := mul_le_mul_of_nonneg_right (condorcet_clock_tail_budget B w wl wh)
    (one_div_pos.mpr pp).le
  have eq : (ClockQuad.β-cut B-w)*(1/p) = W-L-delta B := by
    rw [← sat,ew,← mul_sub,one_div,mul_comm _ p⁻¹,← mul_assoc,inv_mul_cancel₀ pp.ne',one_mul]
    ring
  have e : w*(1/p) = L := by rw [ew]; field_simp
  have pm := mul_le_mul_of_nonneg_left post gn
  have g : I+M/Y-gamma B*L+2*D ≤ gain B*(W-L-delta B) := by
    linarith only [charged,pm,gu,mul_le_mul_of_nonneg_right kl nn]
  rw [div_eq_mul_one_div (cap w)]
  linarith only [mul_le_mul_of_nonneg_right kg nn,u,mul_le_mul_of_nonneg_left g jp,congrArg (J w*gain B*·) eq,
    congrArg (fun l => J w*(1-gamma B)*l) e]

lemma cost_id (h : ℝ) (k : ℕ) (x z : ℕ → Fin 4 → ℝ) (g : ℝ) :
    let input := fun i : Fin 4 => Stream.mk (fun j => x j i) (fun j => z j i)
    let I := total h k (input 1) (input 2) (input 3)
    let T := fun j => x j 1*x j 2*x j 3 - ClockPrivate.I (input 1) (input 2) (input 3) j
    let M := ∑ j ∈ range k, h*z j 0*(T j-z j 1*z j 2*z j 3)
    cost h k (x k 0) g (input 0) (input 1) (input 2) (input 3) =
      I + M/x k 0 - g*ClockReserve.fast h x z k := by
  intro input I T M
  unfold I M total ClockReserve.fast cost
  rw [sum_div,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [ClockMean.four (x j),ClockMean.four (z j)]
  dsimp only [inst,T,input]
  ring

end
end ClockTail

open ClockTail ClockExit Finset
set_option maxHeartbeats 9000000

theorem condorcet_clock_private_tail
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let B := (1-ClockReserve.target)^4
    let p := max ((ClockReserve.target-249/1000*B)/W) ((ClockReserve.target-B)/(W-B))
    let L := ClockReserve.fast h x z k
    let w := p*L
    let y := 1-w-ClockReserve.allowed w
    let J := 4*((1-w)^2+(1-w)*y+y^2)-56/25
    let K := (1-w)^2+2*(1-w)*y+3*y^2
    let P := fun i => x i 1*x i 2*x i 3
    let Q := fun i => z i 1*z i 2*z i 3
    let E := P k-Q k
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let T := fun i => P i-ClockPrivate.I (input 1) (input 2) (input 3) i
    let I := ClockPrivate.total h k (input 1) (input 2) (input 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*(T j-Q j)
    let r := (x k 0-z k 0)/x k 0
    (E+r ≤ 1/200000 ∨
      (w ≤ 6/25 ∧ E+r ≤ 1/5) ∨
      (6/25 ≤ w ∧ 5/3*(E+r) ≤ W-L-x k 0*(58/100)^3+14/1000000)) →
    0 ≤ K*(ClockReserve.allowed w/p-E)+J*(L-I-M/x k 0) +
      r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
  intro W B p F w y J K P Q E input T I M r rem
  obtain ⟨minw,fn,fhi,_⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wl,wh,inv,br,sat⟩ := condorcet_clock_retained_parameters W F minw fn fhi
  change 0 < p at pp
  change 0 ≤ w at wl
  change w ≤ 21/50 at wh
  change ClockEcho.floorP ≤ 1/p at inv
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have inc (j) (hj : j < k) := inactive j (hj.trans_le kn)
  have nx (j) (hj : j < k) := nextTick j (hj.trans_le kn)
  have l (j) (hj : j ≤ k) (i) := (bds j hj i).2.2.1
  have u (j) (hj : j ≤ k) (i) := (bds j hj i).2.2.2.1
  have xp (j) (hj : j ≤ k) (i) : 58/100 ≤ x j i := by
    have a := (bds j hj i).1
    unfold ClockReserve.cap at a
    linarith
  have yp : 0 < x k 0 := by linarith only [xp k le_rfl 0]
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr (u k le_rfl 0)) yp.le
  have trig (j) (hj : j ≤ k) : (P j-Q j)/4 ≤ T j-Q j := by
    change _ ≤ (x j 1*x j 2*x j 3-ClockPrivate.I (input 1) (input 2) (input 3) j)-_
    have te : T j = ClockEcho.joint (x j 1) (x j 2) (x j 3) (z j 1) (z j 2) (z j 3) :=
      ClockEcho.trigger_repr x z j
    change _ ≤ T j-Q j
    rw [te]
    exact ClockEcho.basic_trigger (l j hj 1) (l j hj 2) (l j hj 3)
      (u j hj 1) (u j hj 2) (u j hj 3)
  have tl : 1/4 ≤ T 0 := by
    have a := trig 0 (by omega)
    have q0 : 0 ≤ Q 0 := mul_nonneg (mul_nonneg (l 0 (by omega) 1) (l 0 (by omega) 2))
      (l 0 (by omega) 3)
    rw [show P 0 = 1 by simp [P,start]] at a
    linarith
  have past : (1-x k 0)/4 ≤ F-x k 0*I-M := by
    obtain ⟨up,sig⟩ := condorcet_clock_signal_prefix h pos (by linarith) k x z
      (start 0) (fun j hj i => ⟨l j hj i,u j hj i⟩) inc nx
    have dx (j) (hj : j ≤ k) : x k 0 ≤ x j 0 := by
      induction hj using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih =>
        apply ih.trans
        rw [nx j hj]
        linarith only [mul_le_mul_of_nonneg_left (u j hj.le 0) pos.le]
    apply le_trans _ sig
    rw [div_eq_mul_one_div (1-x k 0)]
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_left tl (sub_nonneg.mpr (bds k le_rfl 0).2.1)
    · exact Finset.sum_nonneg fun j hj =>
        mul_nonneg (sub_nonneg.mpr (dx _ (Finset.mem_range.mp hj)))
          (sub_nonneg.mpr (up j (Finset.mem_range.mp hj)))
  have same : ClockReserve.allowed w = ClockEcho.cap w := by
    unfold ClockReserve.allowed ClockReserve.cap ClockEcho.cap ClockQuad.H
    ring
  have jk : J = ClockEcho.J w ∧ K = ClockEcho.K w := by
    unfold J K y
    rw [same]
    exact ⟨rfl,rfl⟩
  have ql : 0 ≤ Q k := mul_nonneg (mul_nonneg (l k le_rfl 1) (l k le_rfl 2)) (l k le_rfl 3)
  have qp : Q k ≤ P k := by
    have a := l k le_rfl 1
    have b := l k le_rfl 2
    have c := l k le_rfl 3
    have d := u k le_rfl 1
    have e := u k le_rfl 2
    have f := u k le_rfl 3
    have a1 := a.trans d
    have b1 := b.trans e
    unfold Q P
    gcongr
  have Ek : 0 ≤ E := sub_nonneg.mpr qp
  have kpos : 0 ≤ K := by
    rw [jk.2]
    exact le_trans (by unfold ClockEcho.transfer; positivity) (ClockEcho.gains w wl wh).2.1
  have Q1 : Q k ≤ 1 := by
    have hi (i) := (u k le_rfl i).trans (bds k le_rfl i).2.1
    exact mul_le_one₀ (mul_le_one₀ (hi 1) (l k le_rfl 2) (hi 2)) (l k le_rfl 3) (hi 3)
  have signal : -r*K ≤ r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
    have s : 0 ≤ 4/5*(T k-Q k)-4/25*E := by
      have t : E/4 ≤ T k-Q k := trig k le_rfl
      linarith only [t,Ek]
    have b : 4/5+13/10*w ≤ K := by
      rw [jk.2]
      exact (ClockEcho.gains w wl wh).2.1
    have b1 := mul_le_of_le_one_right (show 0 ≤ 4/5+13/10*w by positivity) Q1
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [s,b,b1]) rp
  have bill : K*(E+r) ≤ K*(ClockReserve.allowed w/p)+J*(F-I-M/x k 0) := by
    rw [same,jk.1,jk.2]
    by_cases low : w ≤ 6/25 ∧ E+r ≤ 1/5
    · obtain ⟨e,t⟩ := low
      apply le_trans _ (low_gain p F I M (x k 0) w (xp k le_rfl 0)
        (bds k le_rfl 0).2.1 wl e rfl pp inv past)
      rw [jk.2] at kpos
      linarith only [mul_le_mul_of_nonneg_left t kpos]
    have e : 6/25 ≤ w := by
      rcases rem with a|a|a
      · exact le_of_not_ge (fun h => low ⟨h,by linarith⟩)
      · exact (low a).elim
      · exact a.1
    have valid (i) : ClockPrivate.valid h k (input i) := by
      exact ⟨start i,fun j hj => ⟨l j hj i,u j hj i,(bds j hj i).2.1⟩,
        fun j hj => inc j hj i,fun j hj => nx j hj i⟩
    have price := condorcet_clock_tail_payment h pos small k _ _ _ _
      (valid 0) (valid 1) (valid 2) (valid 3)
      (xp k le_rfl 0) (bds k le_rfl 0).2.1 (xp k le_rfl 1) (xp k le_rfl 2) (xp k le_rfl 3) br
    have prodlo : (58/100)^3 ≤ P k := by
      have a := xp k le_rfl 1
      have b := xp k le_rfl 2
      have c := xp k le_rfl 3
      unfold P
      rw [pow_succ,sq]
      exact mul_le_mul (mul_le_mul a b (by norm_num) (by linarith)) c (by norm_num)
        (mul_nonneg (by linarith) (by linarith))
    have pay : I + M/x k 0 - gamma br*F + 1/50000 ≤
        gain br*(x k 0*(58/100)^3-ClockEcho.delta br) := by
      have q : cost h k (x k 0) (gamma br) (input 0) (input 1) (input 2) (input 3) =
          I+M/x k 0-gamma br*F := cost_id h k x z (gamma br)
      rw [← q]
      exact price
    apply high_gain p F W I M (x k 0) (E+r) w br e wh rfl pp sat (add_nonneg Ek rp) _ pay
    rcases rem with rem|rem|rem
    all_goals try exact (low rem).elim
    all_goals try exact rem.2
    have fhi : F ≤ ClockReserve.fast h x z n :=
      sum_le_sum_of_subset_of_nonneg (range_mono kn) fun j hj _ =>
        mul_nonneg pos.le (sub_nonneg.mpr (prod_le_prod
          (fun i _ => (bounds j (mem_range.mp hj).le i).2.2.1)
          (fun i _ => (bounds j (mem_range.mp hj).le i).2.2.2.1)))
    have nz (i) : z k i ≤ x n i := by
      refine le_trans ?_ (bounds n le_rfl i).2.2.2.1
      have d (j) (kj : k ≤ j) (jn : j ≤ n) : z k i ≤ z j i := by
        induction kj with
        | refl => exact le_rfl
        | step kj ih => exact (ih (by omega)).trans (inactive _ jn i)
      exact d n kn le_rfl
    have loss : z k 0*Q k ≤ ∏ i,x n i := by
      have t := prod_le_prod (s:=univ) (f:=z k) (g:=x n) (fun i _ => l k le_rfl i) (fun i _ => nz i)
      rw [ClockMean.four] at t
      unfold Q
      linarith only [t]
    have dd : x k 0-z k 0 ≤ r := by
      have q : r*x k 0 = x k 0-z k 0 := div_mul_cancel₀ _ yp.ne'
      linarith only [q,mul_le_of_le_one_right rp (bds k le_rfl 0).2.1]
    have post : x k 0*P k-1/200000 ≤ W-F := by
      have a := mul_le_of_le_one_left Ek (bds k le_rfl 0).2.1
      have b := mul_le_of_le_one_right (sub_nonneg.mpr (u k le_rfl 0)) Q1
      unfold W
      unfold E at a rem
      linarith only [fhi,loss,a,b,dd,rem]
    linarith only [post,rem,mul_le_mul_of_nonneg_left prodlo yp.le]
  linarith only [bill,signal]
