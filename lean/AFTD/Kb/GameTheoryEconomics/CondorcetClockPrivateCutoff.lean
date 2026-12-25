import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReciprocal
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_private_cutoff

Topic: social_choice   Node: fd52ed98e1e0

Provenance: helper lemma. IN-2737, OP-4157. For condorcet_clock_private_drift and the companion shared echo estimate. See state/campaigns/condorcet_four_tools/clock_residual.md, experiments 77748, 77758 and 77759.

For four admissible histories with one common input the full private drift inequality holds whenever the fast mass w is at most .24 and the geometric time at observation is at least 2.9w−.002. This includes every time for w at most 1/1450.
-/

namespace ClockEcho
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

lemma short_controls (w : ℝ) (wl : 0 ≤ w) (wh : w ≤ 6/25) :
    J w*w ≤ K w*cap w ∧
    let d := 29/10*w-1/500
    (1-d)*(K w+transfer w*d) ≤ (1+d)*K w*cap w*(2007/2000) := by
  have pos (s t : ℝ) (sp : 0 ≤ s) (tp : 0 ≤ t) :
      let m := s+t
      let a := 6/25*s
      let x := (m-a)*m
      let u := (m-a/(21/50))*(999/1000*m-461/1000*a/(21/50))
      let y := x-u
      let j := 4*(x^2+x*y+y^2)-56/25*m^4
      let k := x^2+2*x*y+3*y^2
      let f := 4/5*m+13/10*a
      let d := 29/10*a-m/500
      0 ≤ k*u-j*a*m ∧
        0 ≤ (m+d)*k*u*(2007/2000)-(m-d)*(k+f*d*m^2)*m^2 := by
    dsimp only
    constructor <;> ring_nf <;> positivity
  obtain ⟨a,b⟩ := pos (25/6*w) (1-25/6*w) (by linarith) (by linarith)
  simp only [show 25/6*w+(1-25/6*w)=1 by ring] at a b
  dsimp only [J,K,cap,transfer,ClockQuad.H]
  exact ⟨by linarith only [a],by linarith only [b]⟩

lemma short_price (w Z : ℝ) (wl : 0 ≤ w) (wh : w ≤ 6/25)
    (zl : 0 ≤ Z) (cutoff : 29/10*w-1/500 ≤ Z) :
    (1-Z)*(K w+transfer w*Z) ≤ (1+Z)*K w*cap w*(2007/2000) := by
  let d := 29/10*w-1/500
  have e : d ≤ Z := cutoff
  have tr : 0 ≤ transfer w := by unfold transfer; positivity
  obtain ⟨jp,tk,_⟩ := gains w wl (by unfold ClockQuad.H; linarith)
  have cp : 1/5 ≤ cap w := by
    have a : 3/7 ≤ 1-w/ClockQuad.H := by unfold ClockQuad.H; linarith
    have b : 1/2 ≤ 999/1000-461/1000*w/ClockQuad.H := by unfold ClockQuad.H; linarith
    unfold cap
    linarith only [mul_le_mul a b (by norm_num) (by linarith)]
  have a : 0 ≤ K w*cap w*(2007/2000)-transfer w/500 := by
    linarith only [mul_le_mul_of_nonneg_left cp (tr.trans tk),tr,tk]
  have t : 0 ≤ Z+d+1/500 := by unfold d; linarith
  have u : 0 ≤ K w*cap w*(2007/2000)+K w-transfer w+transfer w*(Z+d) := by
    linarith only [a,tk,mul_nonneg tr t]
  have b := (short_controls w wl wh).2
  change (1-d)*(K w+transfer w*d) ≤ (1+d)*K w*cap w*(2007/2000) at b
  linarith only [b,mul_nonneg (sub_nonneg.mpr e) u]

lemma past_credit (Y I M L p w : ℝ) (yl : 58/100 ≤ Y) (yu : Y ≤ 1)
    (wl : 0 ≤ w) (wh : w ≤ 6/25) (pw : w = p*L) (pp : 0 < p) (inv : floorP ≤ 1/p)
    (past : (1-Y)/4 ≤ L-Y*I-M) :
    w*(2007/2000)-L ≤ L-I-M/Y := by
  have lf : w*(2007/2000) ≤ L := by
    have a : 2007/2000 ≤ 1/p := le_trans (by norm_num [floorP,room,ClockQuad.β]) inv
    have b : w*(1/p) = L := by rw [pw]; field_simp
    exact (mul_le_mul_of_nonneg_left a wl).trans b.le
  have t : 0 ≤ 1/4-w*(2007/2000) := by linarith
  have yp : 0 < Y := by linarith
  apply le_of_mul_le_mul_left _ yp
  rw [mul_sub Y (L-I),mul_div_cancel₀ _ yp.ne']
  linarith only [past,mul_nonneg (sub_nonneg.mpr yu) t,
    mul_nonneg (show 0 ≤ 2*Y-1 by linarith) (sub_nonneg.mpr lf)]

lemma short_sign (w p L I M Y r P Q T Z : ℝ)
    (wl : 0 ≤ w) (wh : w ≤ 6/25) (pw : w = p*L)
    (pp : 0 < p) (inv : floorP ≤ 1/p)
    (yl : 58/100 ≤ Y) (yu : Y ≤ 1) (rl : 0 ≤ r) (ru : r ≤ 1-Z)
    (ql : 0 ≤ Q) (qp : Q ≤ P)
    (pj : P ≤ 1-Z+Z*Q) (gap : (1+Z)*(P-Q) ≤ 1-Z)
    (trigger : (P-Q)/4 ≤ T-Q)
    (past : (1-Y)/4 ≤ L-Y*I-M)
    (zl : 0 ≤ Z) (cutoff : 29/10*w-1/500 ≤ Z) :
    0 ≤ K w*(cap w/p-(P-Q))+J w*(L-I-M/Y)+
      r*(28/25*(4/5*(T-Q)-4/25*(P-Q))-transfer w*Q) := by
  have tr : 0 ≤ transfer w := by unfold transfer; positivity
  obtain ⟨jp,tk,_⟩ := gains w wl (by unfold ClockQuad.H; linarith)
  have bz : 0 < 1+Z := by linarith
  have a : K w*(P-Q)+r*transfer w*Q ≤ K w*cap w*(2007/2000) := by
    apply le_of_mul_le_mul_left _ bz
    linarith only [short_price w Z wl wh zl cutoff,
      mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr tk),
      mul_le_mul_of_nonneg_left pj (mul_nonneg bz.le tr),
      mul_le_mul_of_nonneg_right ru (mul_nonneg (mul_nonneg bz.le tr) ql)]
  have pay := past_credit Y I M L p w yl yu wl wh pw pp inv past
  have inc := mul_nonneg (sub_nonneg.mpr (short_controls w wl wh).1)
    (sub_nonneg.mpr (le_trans (by norm_num [floorP,room,ClockQuad.β] : (2007:ℝ)/2000 ≤ floorP) inv))
  have wL : w*(1/p) = L := by rw [pw]; field_simp
  have gain := mul_nonneg rl (show 0 ≤ 4/5*(T-Q)-4/25*(P-Q) by linarith)
  rw [div_eq_mul_one_div (cap w)]
  linarith only [a,inc,gain,mul_le_mul_of_nonneg_left pay jp,congrArg (J w * ·) wL]
end
end ClockEcho
namespace ClockEcho
lemma basic_trigger {x y z a b c : ℝ} (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c)
    (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z) :
    (x*y*z-a*b*c)/4 ≤ joint x y z a b c-a*b*c := by
  obtain ⟨u,up,rfl⟩ := exists_nonneg_add_of_le ax
  obtain ⟨v,vp,rfl⟩ := exists_nonneg_add_of_le by'
  obtain ⟨w,wp,rfl⟩ := exists_nonneg_add_of_le cz
  unfold joint cross
  apply sub_nonneg.mp
  ring_nf
  positivity
end ClockEcho

theorem condorcet_clock_private_cutoff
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
    w ≤ 6/25 → 29/10*w-1/500 ≤ 1-(1-h)^k →
    0 ≤ K*(ClockReserve.allowed w/p-E)+J*(L-I-M/x k 0) +
      r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
  intro W B p F w y J K P Q E input T I M r wh cut
  obtain ⟨minw,fn,fhi,_⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wl,_,inv,_⟩ := condorcet_clock_retained_parameters W F minw fn fhi
  change 0 < p at pp
  change 0 ≤ w at wl
  change ClockEcho.floorP ≤ 1/p at inv
  let Z := 1-(1-h)^k
  have zl : 0 ≤ Z := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have inc (j) (hj : j < k) := inactive j (hj.trans_le kn)
  have nx (j) (hj : j < k) := nextTick j (hj.trans_le kn)
  obtain ⟨hi,ub,gap⟩ := condorcet_clock_reciprocal h pos small k x z start bds inc nx
  have l (j) (hj : j ≤ k) (i) := (bds j hj i).2.2.1
  have u (j) (hj : j ≤ k) (i) := (bds j hj i).2.2.2.1
  have xp (j) (hj : j ≤ k) (i) : 58/100 ≤ x j i := by
    have a := (bds j hj i).1
    unfold ClockReserve.cap at a
    linarith
  have yp : 0 < x k 0 := by linarith only [xp k le_rfl 0]
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr (u k le_rfl 0)) yp.le
  have rh : r ≤ 1-Z := (div_le_iff₀ yp).mpr (by
    have a : Z*x k 0 ≤ z k 0 := (hi 0).2
    linarith only [a])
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
  rw [jk.1,jk.2,same]
  exact ClockEcho.short_sign w p F I M (x k 0) r (P k) (Q k) (T k) Z wl wh rfl pp inv
    (xp k le_rfl 0) (bds k le_rfl 0).2.1 rp rh ql qp ub gap (trig k le_rfl) past zl cut
