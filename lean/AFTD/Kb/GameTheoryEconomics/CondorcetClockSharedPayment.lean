import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix

/-!
# condorcet_clock_shared_payment

Topic: social_choice   Node: dbef7385f05e

Provenance: helper lemma. OP-4157, IN-2737. Joint private and shared price test for condorcet_clock_private_drift and condorcet_clock_shared_echo_price. See state/campaigns/condorcet_four_tools/clock_transfer.md.

The shared price is nonnegative if both reciprocal retention bounds and the shared box certificate hold and the private cumulative echo is within two ticks of its projection.
-/

theorem condorcet_clock_shared_payment (p w h q S E Q I T D : ℝ) (b : Bool)
    (pp : 0 < p) (wl : 0 ≤ w) (wh : w ≤ 21/50)
    (ql : 0 ≤ q) (qh : q ≤ 1) (small : 1000000000000*h ≤ 1)
    (pre : I ≤ D+2*h) (low : ClockEcho.floorP ≤ 1/p)
    (post : p*(S-ClockEcho.delta b) ≤ ClockQuad.β-ClockEcho.cut b-w)
    (pay : 0 ≤ ClockEcho.bill b w
      ⟨1-ClockEcho.eta q, ClockEcho.eta q*S, ClockEcho.eta q, E, Q, D, T, 1⟩) :
    0 ≤ (ClockEcho.K w*ClockEcho.cap w+ClockEcho.J w*w)/p +
       (ClockEcho.transfer w-2*ClockEcho.K w)*E - (ClockEcho.K w+28/25)*Q -
       ClockEcho.J w*I + 56/25*T := by
  have f := ClockEcho.budget b wh
  obtain ⟨_,_,en,eh⟩ := ClockEcho.widths ql qh
  obtain ⟨jp,_,kk⟩ := ClockEcho.gains w wl wh
  have jt : ClockEcho.J w ≤ 12 := by
    have c : 0 ≤ ClockEcho.cap w := by
      unfold ClockEcho.cap ClockQuad.H
      exact mul_nonneg (by linarith) (by linarith)
    have u : ClockEcho.cap w ≤ 1 := by
      unfold ClockEcho.cap ClockQuad.H
      apply mul_le_one₀ <;> linarith
    let x := 1-w
    let y := x-ClockEcho.cap w
    have xx : x^2 ≤ 1 := by unfold x; nlinarith
    have yy : y^2 ≤ 1 := by unfold y x; nlinarith
    have xy : x*y ≤ 1 := by nlinarith [sq_nonneg (x-y)]
    change 4*(x^2+x*y+y^2)-56/25 ≤ 12
    linarith
  have jerr : ClockEcho.J w*I ≤ ClockEcho.J w*D+1/10000 := by
    linarith only [mul_le_mul_of_nonneg_left pre jp,
      mul_le_mul_of_nonneg_left small jp,jt]
  have hd : S-ClockEcho.delta b ≤ 1/p*(ClockQuad.β-ClockEcho.cut b-w) := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀' pp]
    exact post
  let z := ClockQuad.β-ClockEcho.cut b-w
  have z0 : 0 < z := f
  have v : z*ClockEcho.floorP*(1-ClockEcho.eta q)+ClockEcho.eta q*S -
      ClockEcho.delta b*ClockEcho.eta q ≤ z*(1/p) := by
    change S-ClockEcho.delta b ≤ 1/p*z at hd
    linarith only [mul_le_mul_of_nonneg_left hd en,mul_le_mul_of_nonneg_left low
      (mul_nonneg z0.le (sub_nonneg.mpr eh))]
  have a := mul_le_mul_of_nonneg_left v kk
  apply nonneg_of_mul_nonneg_right _ z0
  unfold ClockEcho.bill at pay
  dsimp only at pay
  rw [div_eq_mul_one_div (_ + _)]
  unfold z at *
  linarith only [pay,a,mul_le_mul_of_nonneg_left jerr f.le]
