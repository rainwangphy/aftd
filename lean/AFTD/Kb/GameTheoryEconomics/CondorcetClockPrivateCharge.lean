import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_private_charge

Topic: social_choice   Node: 42c76fa8f6a1

Provenance: helper lemma. OP-4157, IN-2737. Joint private and shared price test for condorcet_clock_private_drift and condorcet_clock_shared_echo_price. See state/campaigns/condorcet_four_tools/clock_transfer.md.

Under either binding retention budget, a lower bound S for suffix credit gives a lower bound on the private price at any real multiplier γ for which the displayed polynomial coefficient is nonnegative.
-/

theorem condorcet_clock_private_charge (W L C p w γ E σ S : ℝ) (b : Bool)
    (pp : 0 < p) (wh : w ≤ 21/50) (ew : w = p*L)
    (sat : p*(W-ClockEcho.delta b) = ClockQuad.β-ClockEcho.cut b)
    (post : S ≤ W-L)
    (mult : 0 ≤ ClockEcho.K w * ClockEcho.cap w + ClockEcho.J w*w*(1-γ)) :
    (ClockEcho.K w * ClockEcho.cap w + ClockEcho.J w*w*(1-γ))*(S-ClockEcho.delta b) /
      (ClockQuad.β-ClockEcho.cut b-w) - ClockEcho.K w * E + σ - ClockEcho.J w*(C-γ*L)
    ≤ ClockEcho.K w*(ClockEcho.cap w/p-E)+ClockEcho.J w*(L-C)+σ := by
  have fs := ClockEcho.budget b wh
  have ub : (S-ClockEcho.delta b)/(ClockQuad.β-ClockEcho.cut b-w) ≤ 1/p := by
    apply (div_le_div_iff₀ fs pp).mpr
    linarith only [mul_le_mul_of_nonneg_left post pp.le,sat,ew]
  rw [mul_div_assoc]
  have t := mul_le_mul_of_nonneg_left ub mult
  have v : w*(1/p) = L := by rw [ew]; field_simp
  rw [div_eq_mul_one_div (ClockEcho.cap w)]
  linarith only [t,congrArg ((ClockEcho.J w*γ)* ·) v,congrArg (ClockEcho.J w * ·) v]
