import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_forward_gap

Topic: social_choice   Node: c68d5d3050f2

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77379, 77381 and 77382, state/campaigns/condorcet_four_tools/clock_recovery.md.

Compare a survival sequence with a fixed lower bound on inactive mass to a fastest sequence starting at the same value. Its excess survival after n steps is bounded below by the initial excess inactive mass times elapsed time less an explicit quadratic cost.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockEcho
noncomputable section
set_option maxHeartbeats 5000000

def waitCost (Y B : ℝ) := B-Y+cap (1-Y)
def bend (Y B : ℝ) := (waitCost Y B+(accel Y-1)*cap (1-Y))/2
def recovery (Y B t : ℝ) := waitCost Y B*t-bend Y B*t^2

lemma forward_tangent {Y y : ℝ} (ly : 58/100 ≤ y) (uy : y ≤ Y) :
    cap (1-y) ≤ cap (1-Y) ∧
    y-cap (1-y) ≤ Y-cap (1-Y)+(accel Y-1)*(Y-y) := by
  unfold cap accel ClockQuad.H
  constructor
  · have t : 0 ≤ 146/100/(21/50:ℝ)-461/1000/(21/50)^2*((1-y)+(1-Y)) := by
      linarith
    linarith only [mul_nonneg t (sub_nonneg.mpr uy)]
  · linarith only [sq_nonneg (Y-y)]

lemma forward_algebra (Y B h t x y x' y' : ℝ) (yl : 58/100 ≤ Y) (yh : Y ≤ 1)
    (hp : 0 < h) (hs : h ≤ 1) (bp : Y-cap (1-Y) ≤ B)
    (lower : y-cap (1-y) ≤ Y-cap (1-Y)+(accel Y-1)*(Y-y))
    (range : Y-y ≤ t*cap (1-Y))
    (step : (1-h)*x+h*B ≤ x') (fast : y' = y-h*cap (1-y))
    (gap : recovery Y B t ≤ x-y) :
    recovery Y B (t+h) ≤ x'-y' := by
  have ap : 0 ≤ accel Y-1 := by unfold accel ClockQuad.H; linarith
  have cp := (coeff_limits yl yh).2.2
  have dc : 0 ≤ waitCost Y B := by unfold waitCost; linarith
  have k : 0 ≤ bend Y B := by unfold bend; positivity
  have a := mul_le_mul_of_nonneg_left range ap
  have b := mul_le_mul_of_nonneg_left (lower.trans (add_le_add le_rfl a)) hp.le
  have c := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hs)
  have d := mul_nonneg k (add_nonneg (sq_nonneg h) (mul_nonneg hp.le (sq_nonneg t)))
  unfold recovery at c ⊢
  unfold bend waitCost at c d ⊢
  linarith only [step,b,c,d,fast]
end
end ClockEcho

theorem condorcet_clock_forward_gap (h : ℝ) (n : ℕ) (x y : ℕ → ℝ) (B : ℝ)
    (hp : 0 < h) (hs : h ≤ 1) (init : x 0 = y 0)
    (bp : y 0-ClockEcho.cap (1-y 0) ≤ B)
    (box : ∀ j ≤ n, 58/100 ≤ y j ∧ y j ≤ 1)
    (step : ∀ j < n, (1-h)*x j+h*B ≤ x (j+1))
    (fast : ∀ j < n, y (j+1) = y j-h*ClockEcho.cap (1-y j)) :
    ClockEcho.recovery (y 0) B (n*h) ≤ x n-y n := by
  have a (j : ℕ) (hj : j ≤ n) :
      y j ≤ y 0 ∧ y 0-y j ≤ (j*h)*ClockEcho.cap (1-y 0) ∧
      ClockEcho.recovery (y 0) B (j*h) ≤ x j-y j := by
    induction j with
    | zero => simp [init,ClockEcho.recovery]
    | succ j ih =>
      obtain ⟨up,span,gap⟩ := ih (by omega)
      obtain ⟨l,u⟩ := box j (by omega)
      obtain ⟨s,t⟩ := ClockEcho.forward_tangent l up
      have cp := (ClockEcho.coeff_limits l u).2.2
      have m := fast j hj
      rw [Nat.cast_succ,add_mul,one_mul]
      refine ⟨?_,?_,?_⟩
      · linarith only [m,up,mul_nonneg hp.le cp]
      · linarith only [span,m,mul_le_mul_of_nonneg_left s hp.le]
      · exact ClockEcho.forward_algebra _ _ _ _ _ _ _ _ (box 0 (by omega)).1
          (box 0 (by omega)).2 hp hs bp t span (step j hj) m gap
  exact (a n le_rfl).2.2
