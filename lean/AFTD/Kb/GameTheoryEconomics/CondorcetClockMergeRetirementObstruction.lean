import AFTD.Prelude

/-!
# condorcet_clock_merge_retirement_obstruction

Topic: social_choice   Node: c5e1bd73900b

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77238–39, state/campaigns/condorcet_four_tools/clock_incidence.md. A test of the merger inequality for stopped clocks.

For the first-event rational losses with disappearance rate two and initial readiness .79, two observers each using three private clocks and a fourth input have loss more than .0033 higher when the fourth input is shared than when it is independent.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockDrop
-- Fuel bounds the number of further silent departures.
def disjointLoss : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | n+1, i, j =>
      if i=0 ∨ j=0 then 0 else
        (1+i*disjointLoss n (i-1) j+j*disjointLoss n i (j-1))/(2*((i:ℚ)+j))

def commonLoss : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 0
  | n+1, i, j =>
      (1-1/(((i:ℚ)+1)*(j+1))+disjointLoss n i j+
        i*commonLoss n (i-1) j+j*commonLoss n i (j-1))/(2*((i:ℚ)+j+1))

def a : ℚ := 79/100
def prob (i : ℕ) : ℚ := Nat.choose 3 i * a^i * (1-a)^(3-i)
def mix (f : ℕ → ℚ) : ℚ :=
  prob 0 * f 0 + prob 1 * f 1 + prob 2 * f 2 + prob 3 * f 3
def merged := mix fun i => mix fun j =>
  (1-a)*disjointLoss 8 i j + a*commonLoss 8 i j
def split := mix fun i => mix fun j =>
  (1-a)^2*disjointLoss 8 i j +
    a*(1-a)*(disjointLoss 8 (i+1) j + disjointLoss 8 i (j+1)) +
    a^2*disjointLoss 8 (i+1) (j+1)
end ClockDrop

theorem condorcet_clock_merge_retirement_obstruction :
    ClockDrop.split + 33/10000 < ClockDrop.merged := by
  decide +kernel
