import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRulesOfSigns
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns0
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns1
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns2
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns3
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns4
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns5
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns6
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateSigns7
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign

/-!
# condorcet_clock_late_rules

Topic: social_choice   Node: 56b25903c382

Provenance: helper lemma. Serves OP-4157 (IN-2737). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

For every time parameter q with 0<q<=1/5, common survival Y in [.58,1], fast mass w in [.24,.42], common readiness u between 0 and the ceiling top(q,Y) with u/(1-Z)<=(1-Y)/Z where Z is the elapsed time at q, and each of the two retention branches, there is a price rule for q, Y, w and the ratio u/Y. A price rule is a multiplier of absolute value at most two with nonnegative sign coefficient and two symmetric trilinear prices, linear in each argument for the first one, that satisfy the ordered retirement inequality with an error of 77/10^12 and the terminal budget at all triples of the five moment vectors.
-/

theorem condorcet_clock_late_rules : ClockFive.covers := by
  refine condorcet_clock_late_rules_of_signs ?_
  intro m hm
  interval_cases m
  · exact condorcet_clock_late_signs_0
  · exact condorcet_clock_late_signs_1
  · exact condorcet_clock_late_signs_2
  · exact condorcet_clock_late_signs_3
  · exact condorcet_clock_late_signs_4
  · exact condorcet_clock_late_signs_5
  · exact condorcet_clock_late_signs_6
  · exact condorcet_clock_late_signs_7
