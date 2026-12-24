import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedCapObstruction

/-!
# condorcet_clock_last_bonus_obstruction

Topic: social_choice   Node: 044733745b4c

Provenance: helper lemma. OP-4157, IN-2719, experiments 77191 and 77201. See state/campaigns/condorcet_four_tools/clock_extra.md. A test of two retention formulas only.

In the two-common-clock rational sums with seed probability .42, giving the last step alone an extra .25 allowance for all children failing leaves more than .42027 fast credit. Giving both steps a .249 allowance fits the retention probabilities below 1 minus the allowance and lowers the final fast share below .417.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockBonus
open AnchorCredit
def rate : ℚ := 249/1000
def first : ℚ := (target-rate*(1-target)^4) / score
def weight (p : ℚ) (s i : ℕ) := p * mass 2 i / ((s+i : ℕ) : ℚ)
def coeff (p : ℚ) (s i : ℕ) : ℚ :=
  if i = 0 then 1 - weight p s 1 - weight p s 2 else weight p s i
def stopped (p : ℚ) (i : ℕ) : ℚ :=
  coeff p 0 i - if i = 0 then 0 else p * mass 2 i
def three (f : ℕ → ℚ) : ℚ := f 0 + f 1 + f 2
def integ (f : ℕ → ℚ) (s : ℕ) :=
  three fun i => three fun j =>
    if i+j+s = 0 then 0 else f i * f j / ((i+j+s : ℕ) : ℚ)
def rawFast (p : ℚ) : ℚ :=
  mass 2 0 * (integ (coeff p 0) 0 - integ (stopped p) 0) +
    mass 2 1 * integ (coeff p 1) 1 + mass 2 2 * integ (coeff p 2) 2
def rawTotal (p : ℚ) := rawFast p + mass 2 0 * (coeff p 0 0)^2
def blank (p : ℚ) := (1-target)^2 * (coeff p 0 0 - p*mass 2 0)^2
def lastKeep (p q : ℚ) := (target-q*blank p) / rawTotal p
end ClockBonus

theorem condorcet_clock_last_bonus_obstruction :
    let old := AnchorCredit.keep
    let newKeep := ClockBonus.first
    let q := ClockBonus.rate
    42027/100000 < ClockBonus.lastKeep old (1/4) * ClockBonus.rawFast old ∧
    newKeep + q ≤ 1 ∧ ClockBonus.lastKeep newKeep q + q ≤ 1 ∧
    ClockBonus.lastKeep newKeep q * ClockBonus.rawFast newKeep < 417/1000 := by
  decide +kernel
