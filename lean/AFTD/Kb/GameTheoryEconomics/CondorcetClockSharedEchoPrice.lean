import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedPayment
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRaiseCommon
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedMonotone
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation

/-!
# condorcet_clock_shared_echo_price

Topic: social_choice   Node: d11e8449f6f9

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77360–62 and state/campaigns/condorcet_four_tools/clock_transfer.md. This is the first of the two separate price tests for four conditionally identical replies.

For four independent stopping histories, one of them shared by all replies, the shared echo term of the variance-adjusted tangent is nonnegative. The two retention branches and the quadratic ceiling are used at the observation. This is the other half of the test paired with condorcet_clock_private_drift.
-/

open Finset ClockQuad ClockRace ClockBand ClockMean
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace ClockEcho
noncomputable section

def future (q Z d e f : ℝ) :=
  let m := (slow q+marked Z d+marked Z e+marked Z f)/4
  slow q*base Z d*base Z e*base Z f-sc d*sc e*sc f*R m 1 - 1/100000

lemma future_le {Z r : ℝ} {b : Bool} (par : Param Z r b) (x c : Fin 4 → ℝ)
    (eq : ∀ i, x i = base Z (c i)) (rng : ∀ i, rangeOK (1-r) (c i)) :
    future (1-r) Z (c 1) (c 2) (c 3) ≤ fee x ![0,c 1,c 2,c 3] - 1/100000 := by
  have dims' (i) := ClockMean.in_bounds par ((bounds par).1.trans (rng i).1) (rng i).2
  have box (i) : 58/100 ≤ marked Z (c i) ∧ marked Z (c i) ≤ 1 :=
    ⟨scale_lo (dims' i).1 (dims' i).2.2,scale_hi (dims' i).2.1⟩
  have x0 : slow (1-r) ≤ x 0 := by
    rw [← first par,eq]
    unfold base
    linarith only [mul_le_mul_of_nonneg_left (rng 0).1 par.zp.le]
  have bot := (widths (from_param par).2.1 (from_param par).2.2.le).1
  have top : x 0 ≤ 1 := by rw [eq]; exact (dims' 0).2.1
  have rise := condorcet_clock_raise_common _ _ _ _ _ (box 1) (box 2) (box 3) bot x0 top
  have sf : sc 0 = 1 := by norm_num [sc,L]
  have made (i) : sc (c i)*marked Z (c i) = base Z (c i) :=
    mul_div_cancel₀ _ (scale_pos (c i)).ne'
  have ex := mul_le_mul_of_nonneg_left rise (mul_nonneg
    (mul_nonneg (scale_pos (c 1)).le (scale_pos (c 2)).le) (scale_pos (c 3)).le)
  have aux (a : ℝ) :
      sc (c 1)*sc (c 2)*sc (c 3)*(a*marked Z (c 1)*marked Z (c 2)*marked Z (c 3)) =
        a*base Z (c 1)*base Z (c 2)*base Z (c 3) := by
    rw [← made 1,← made 2,← made 3]
    ring
  rw [mul_sub,mul_sub,aux,aux] at ex
  have val : avg (res ![0,c 1,c 2,c 3] x) =
      (x 0+marked Z (c 1)+marked Z (c 2)+marked Z (c 3))/4 := by
    simp [avg,res,Fin.sum_univ_succ,sf,marked,eq]
    <;> ring
  unfold future fee
  dsimp only
  rw [val]
  simp [Fin.prod_univ_succ,sf]
  rw [eq 1,eq 2,eq 3]
  linarith only [ex]

lemma echo_eval (x z : ℕ → Fin 4 → ℝ) (k : ℕ) :
    let a := fun i : Fin 4 => ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    x k 1*x k 2*x k 3-ClockPrivate.I (a 1) (a 2) (a 3) k =
      joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) := by
  dsimp only [ClockPrivate.I,ClockPrivate.A,ClockPrivate.B,joint,cross]
  ring

lemma split_price (p w F I E Q T : ℝ) (pp : 0 < p) (wf : w = p*F) :
    K w*(cap w/p-2*E-Q)+J w*(F-I) + 28/25*(2*T-Q)+transfer w*E =
      (K w*cap w+J w*w)/p - J w*I +
      ((transfer w-2*K w)*E - (K w+28/25)*Q + 56/25*T) := by
  subst w
  field_simp
  ring

lemma zero_price (p a b c : ℝ) (pp : 0 < p) (recip : floorP ≤ 1/p)
    (ap : 0 ≤ a) (bp : 0 ≤ b) (cp : 0 ≤ c) (ah : a ≤ 1) (ch : c ≤ 1) :
    0 ≤ (K 0*cap 0+J 0*0)/p - J 0*0 +
      ((transfer 0-2*K 0)*(1-a*b*c)-(K 0+28/25)*(a*b*c)+56/25*joint 1 1 1 a b c) := by
  have rp : 1 ≤ 1/p := le_trans (by norm_num [floorP,room,β]) recip
  rw [one_div] at rp
  rw [div_eq_mul_one_div]
  norm_num [K,J,cap,transfer,joint,cross,H]
  <;> linarith only [rp,ap,bp,cp,mul_nonneg ap bp,mul_nonneg bp cp,mul_nonneg cp ap,
    mul_nonneg (mul_nonneg ap bp) cp,mul_le_of_le_one_right (mul_nonneg ap bp) ch,
    mul_le_of_le_one_left (mul_nonneg bp cp) ah]

end
end ClockEcho

theorem condorcet_clock_shared_echo_price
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
    0 ≤ K*(ClockReserve.allowed w/p-2*E-Q k)+J*(L-I) +
      28/25*(2*T k-Q k)+(4/5+13/10*w)*E := by
  intro W B p F w y J K P Q E input T I
  obtain ⟨minw,fn,fhi,post,history⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wl,wh,inv,b,sat⟩ := condorcet_clock_retained_parameters W F minw fn fhi
  change 0 < p at pp
  change 0 ≤ w at wl
  change w ≤ 21/50 at wh
  change ClockEcho.floorP ≤ 1/p at inv
  change p * (W-ClockEcho.delta b) = β-ClockEcho.cut b at sat
  have same (a : ℝ) : ClockReserve.allowed a = ClockEcho.cap a := by
    unfold ClockReserve.allowed ClockReserve.cap ClockEcho.cap H
    ring
  have jk : J = ClockEcho.J w ∧ K = ClockEcho.K w := by
    unfold J K y
    rw [same]
    exact ⟨rfl,rfl⟩
  have terr : T k = ClockEcho.joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) :=
    ClockEcho.echo_eval x z k
  rw [jk.1,jk.2,same,terr]
  rw [show (4/5+13/10*w) = ClockEcho.transfer w from rfl]
  rw [ClockEcho.split_price p w F _ _ _ _ pp rfl]
  rcases Nat.eq_zero_or_pos k with e|kp
  · have wz : w = 0 := by simp [w,F,e,ClockReserve.fast]
    have iz : I = 0 := by simp [I,e,ClockPrivate.total]
    have pk : P k = 1 := by simp [P,e,start]
    unfold E
    rw [wz,iz,pk,show x k 1 = 1 by rw [e,start],show x k 2 = 1 by rw [e,start],
      show x k 3 = 1 by rw [e,start]]
    exact ClockEcho.zero_price p (z k 1) (z k 2) (z k 3) pp inv
      (bounds k kn 1).2.2.1 (bounds k kn 2).2.2.1 (bounds k kn 3).2.2.1
      ((bounds k kn 1).2.2.2.1.trans (bounds k kn 1).2.1)
      ((bounds k kn 3).2.2.2.1.trans (bounds k kn 3).2.1)
  let Z := 1-(1-h)^k
  obtain ⟨r,f,c,par,mark,ip⟩ := history kp
  have eq (i) : x k i = base Z (c i) := (mark i).2.1
  have rng (i) : ClockEcho.rangeOK (1-r) (c i) := (mark i).1
  have cm (i) : c i ≤ z k i := (le_max_left _ _).trans (mark i).2.2
  have mx (i) := (bounds k kn i).2.2.2.1
  have dn (i) := (ClockEcho.dims par (rng i)).1
  have dm : ![0,c 1,c 2,c 3] ≤ z k := by
    intro i
    fin_cases i
    · exact (bounds k kn 0).2.2.1
    · exact cm 1
    · exact cm 2
    · exact cm 3
  let S := ClockEcho.future (1-r) Z (c 1) (c 2) (c 3)
  have sp : S ≤ W-F := by
    have t : S ≤ fee (x k) ![0,c 1,c 2,c 3]-1/100000 :=
      ClockEcho.future_le par (x k) c eq rng
    linarith only [t,(post _ dm).1]
  have ss : p*(S-ClockEcho.delta b) ≤ β-ClockEcho.cut b-w := by
    change _ ≤ β-ClockEcho.cut b-p*F
    linarith only [mul_le_mul_of_nonneg_left sp pp.le,sat]
  obtain ⟨et,ql,qh⟩ := ClockEcho.from_param par
  have pay := condorcet_clock_shared_echo_box par w (c 1) (c 2) (c 3) b
    wl wh (rng 1) (rng 2) (rng 3)
  unfold ClockEcho.full at pay
  rw [et] at pay
  let d := fun i => off Z (c i)
  have smallPrice := condorcet_clock_shared_payment p w h (1-r) S
    (base Z (c 1)*base Z (c 2)*base Z (c 3)-d 1*d 2*d 3) (d 1*d 2*d 3) I
    (ClockEcho.joint (base Z (c 1)) (base Z (c 2)) (base Z (c 3)) (d 1) (d 2) (d 3))
    _ b pp wl wh ql qh.le small ip inv ss pay
  have mono := condorcet_clock_shared_monotone w (x k 1) (x k 2) (x k 3) (d 1) (d 2) (d 3)
    (z k 1) (z k 2) (z k 3) wl wh (dn 1) (dn 2) (dn 3)
    (mark 1).2.2 (mark 2).2.2 (mark 3).2.2 (mx 1) (mx 2) (mx 3)
  dsimp only at mono
  rw [← eq 1,← eq 2,← eq 3] at smallPrice
  unfold E P Q
  linarith only [mono,smallPrice]
