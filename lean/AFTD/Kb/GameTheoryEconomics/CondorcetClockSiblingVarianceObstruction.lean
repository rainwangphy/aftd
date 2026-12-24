import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedCapObstruction

/-!
# condorcet_clock_sibling_variance_obstruction

Topic: social_choice   Node: 440942edf738

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77244–45, state/campaigns/condorcet_four_tools/clock_pair.md. This tests the rational drift expression at one observation.

At the rational observation z=1/300 immediately after a common clock is retired, the fourth moment drift of four replies minus the marginal price plus the change in survival variance is less than −.0000008. Using weight 1.1 for the variance gives a positive drift at the same observation.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockCut
open AnchorCredit
def z : ℚ := 1/300
def X : ℚ := slow + fast*z
def term (n k j : ℕ) := mass n j * (1-z^j) / ((k+j : ℕ) : ℚ)
def past (k : ℕ) := term 3 k 1 + term 3 k 2 + term 3 k 3
def flow := term 4 0 1 + term 4 0 2 + term 4 0 3 + term 4 0 4
def score := flow + X*(slow^3 + mass 3 1*z + mass 3 2*z^2/2 + mass 3 3*z^3/3)
def p := (target-249/1000*(1-target)^4)/score
def xbar := 1-p*flow
def ybar := xbar-(1-p*flow/fast)*(999/1000-461/1000*p*flow/fast)
def surv (k : ℕ) := 1-p*past k
def ready := p*(X^3-slow^3)
def slope (a b : ℚ) := (a+b)*(a^2+b^2)
def diff (k : ℕ) (r : ℚ) :=
  slope (surv k) (surv k - ready) - slope xbar ybar - 2*r*(surv k - xbar)
def drift (r : ℚ) := ready*(slow*diff 0 r + fast*z*diff 1 r)
end ClockCut

theorem condorcet_clock_sibling_variance_obstruction :
    ClockCut.drift 1 < -(8/10000000) ∧ 0 < ClockCut.drift (11/10) := by
  decide +kernel
