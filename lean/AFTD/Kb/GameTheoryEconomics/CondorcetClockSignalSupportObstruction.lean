import AFTD.Prelude

/-!
# condorcet_clock_signal_support_obstruction

Topic: social_choice   Node: e4e8a0338ea7

Provenance: helper lemma. OP-4157, IN-2719. Experiment 77362, state/campaigns/condorcet_four_tools/clock_transfer.md. This is a rational test of the formulas. No exact realization as a trajectory is asserted.

For the given rational moment values, the marginal ceiling and private active count bounds hold. The displayed private contribution with support Q+E/3 is below −.00009 while the support Q+2E/5 gives more than .00079. The other price term exceeds .13.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockSupport
def L : ℚ := 285830874/1000000000
def I : ℚ := 186222907/1000000000
def M : ℚ := 41327762/1000000000
def X : ℚ := 751749470/1000000000
def W : ℚ := 565016293/1000000000
def Q : ℚ := 77119531/1000000000
def E : ℚ := 388625983/1000000000
def T : ℚ := 234764622/1000000000
def r : ℚ := 395200844/1000000000
def H : ℚ := 21/50
def beta : ℚ := 10003/20000
def room := (1-beta)^4
def p := (beta-room)/(W-room)
def w := p*L
def U (z : ℚ) := (1-z/H)*(999/1000-461/1000*z/H)
def y := 1-w-U w
def K := (1-w)^2+2*(1-w)*y+3*y^2
def J := 4*((1-w)^2+(1-w)*y+y^2)-56/25
def price (v : ℚ) :=
  K*(U w/p-E)+J*(L-I-M/X)+r*(28/25*(2*v*(T-Q)-v^2*E)-(4/5+13/10*w)*Q)
def pay := K*(U w/p-2*E-Q)+J*(L-I)+28/25*(2*T-Q)+(4/5+13/10*w)*E
end ClockSupport

theorem condorcet_clock_signal_support_obstruction :
    751/1000 < ClockSupport.p ∧ ClockSupport.p < 1 ∧
    0 < ClockSupport.w ∧ ClockSupport.w < 21/50 ∧
    ClockSupport.Q+ClockSupport.E/4 ≤ ClockSupport.T ∧
    ClockSupport.T ≤ ClockSupport.Q+ClockSupport.E/2 ∧
    ClockSupport.p*ClockSupport.X*(ClockSupport.E+ClockSupport.r*ClockSupport.Q) ≤
      ClockSupport.U ClockSupport.w ∧
    ClockSupport.price (1/3) < -(9/100000) ∧
    79/100000 < ClockSupport.price (2/5) ∧ 13/100 < ClockSupport.pay := by
  decide +kernel
