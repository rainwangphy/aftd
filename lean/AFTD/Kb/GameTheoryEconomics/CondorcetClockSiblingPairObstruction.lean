import AFTD.Prelude

/-!
# condorcet_clock_sibling_pair_obstruction

Topic: social_choice   Node: 82ec6a947c6c

Provenance: helper lemma. OP-4157, IN-2719, experiment 77215. The formulas and their interpretation are in state/campaigns/condorcet_four_tools/clock_pair.md. No assertion about elections.

In the rational moment formulas for three shared seeds and one private seed of mass .395 and disappearance rate two, the readiness line lies below the ceiling and retention is between .751 and one, but at z=.6 the survival moment exceeds .05 while the second price fails by more than .02.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockPairExample
def f : ℚ := 79/200
def l : ℚ := 1-f
def limit (w : ℚ) : ℚ := (1-w/(21/50)) * (999/1000-461/1000*w/(21/50))
def flow (z : ℚ) := 4*l^3*f*(1-z)+4*l*f^3*(1-z^3)/3
def score := l^4 + flow 0
def beta : ℚ := 10003/20000
def p := (beta - (1-beta)^4) / (score-(1-beta)^4)
def z : ℚ := 3/5
def x := l + f*z
def b := l - f*z
def rate := x^4 - b^4
def cross (j : ℕ) := (x^(5-j)-b^(5-j))*(b^j-(l-f)^j)/(4*(j:ℚ))
def overlap := cross 1 + cross 2 + cross 3 + cross 4
def cov := p^2*(rate*flow z-overlap)
def q2 := 2*cov + p*rate*limit (p*flow z) - p^2*(x^5-b^4*(2*x-b))
end ClockPairExample

theorem condorcet_clock_sibling_pair_obstruction :
    (∀ w : ℚ, 2*(ClockPairExample.f-w) ≤ ClockPairExample.limit w) ∧
    751/1000 < ClockPairExample.p ∧ ClockPairExample.p < 1 ∧
    1/20 < ClockPairExample.cov ∧ ClockPairExample.q2 < -(1/50) := by
  constructor
  · intro w
    unfold ClockPairExample.f ClockPairExample.limit
    nlinarith only [sq_nonneg (w-((1460/1000*(50/21)-2)/(2*(461/1000)*(50/21)^2)))]
  · decide +kernel
