import AFTD.Prelude

/-!
# condorcet_clock_all_shared_tangent_obstruction

Topic: social_choice   Node: 4bc993cbbea2

Provenance: helper lemma. OP-4157, IN-2719. Experiment 77295, state/campaigns/condorcet_four_tools/clock_screen.md. This tests one proposed lower estimate.

In the rational test for four fully shared copies of the fastest quadratic inputs at z=.1, the raw budget is .501694145832, the retention lies in (.751,1) and the fast mass is between zero and .42. The variance-adjusted marginal tangent divided by readiness is below −.028, while the full cubic divided by readiness exceeds .424.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockAllFast
def H : ℚ := 21/50
def target : ℚ := 10003/20000
def inactive : ℚ := (1-target)^4
def cap (w : ℚ) := (1-w/H)*(999/1000-461/1000*w/H)
def flow (z : ℚ) := H * (
  24389/31250*(1-z) + 380973/625000*(1-z^2)/2 - 3774437/6250000*(1-z^3)/3 -
  17414229/125000000*(1-z^4)/4 + 109541437/250000000*(1-z^5)/5 +
  7013193/500000000*(1-z^6)/6 - 97972181/1000000000*(1-z^7)/7)
def z : ℚ := 1/10
def a := 1-H*(1-z)
def d := cap (1-a)
def b := a-d
def W := flow 0 + (1-H)^4
def p := (target-inactive)/(W-inactive)
def w := p*flow z
def x := 1-w
def y := x-cap w
def share := (4*b^3*d+3*b^2*d^2+4*b*d^3/3+d^4/4)/(a^4-b^4)
def tangent := (x^2+2*x*y+3*y^2)*(x-y-p) +
  (4*(x^2+x*y+y^2)-13/5)*w + 13/10*p*share
def cubic := (2-p)*(1+(1-p)^2) - (x+y)*(x^2+y^2) - 13/5*w + 13/10*p*share
end ClockAllFast

theorem condorcet_clock_all_shared_tangent_obstruction :
    ClockAllFast.W = 501694145832/1000000000000 ∧
    751/1000 < ClockAllFast.p ∧ ClockAllFast.p < 1 ∧
    0 < ClockAllFast.w ∧ ClockAllFast.w < 21/50 ∧
    ClockAllFast.tangent < -(28/1000) ∧ 424/1000 < ClockAllFast.cubic := by
  decide +kernel
