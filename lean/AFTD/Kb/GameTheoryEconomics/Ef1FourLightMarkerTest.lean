import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightShortCases
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightFirstZero
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate01
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate03
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate10
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate13
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate30
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightAlternate31

/-!
# ef1_four_light_marker_test

Topic: fair_division   Node: 2b905410d23b

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. Normalize distinct favorites and the four colors of a rainbow path.

Three observers strictly rank bundles at different slots on a board with three pending markers. A light seating assigns at most one marker to the spare and at most two to the spare and any one slot combined. Each observer passes EF1 against all slots using only the three markers. For distinct favorites 012 at the bare board there is a light seating or some slot becomes unanimous whenever any one marker goes there. Now suppose the bare majority is 0 or all votes differ and this unanimity property holds at 0. Successive majority-or-missing colors 123 imply a light seating if colors 013 in some order occur at levels one, two and three on subplacements of one possibly different full placement.
-/

theorem ef1_four_light_marker_test {α : Type} [LinearOrder α] : EfLight.Test α := by
  apply EfLight.finish ef1_four_light_short_cases.1
  intro x p hp
  fin_cases x
  · exact ef1_four_light_first_zero
  · simp only [EfLight.pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ef1_four_light_alternate_01
    · exact ef1_four_light_alternate_03
    · exact ef1_four_light_alternate_10
    · exact ef1_four_light_alternate_13
    · exact ef1_four_light_alternate_30
    exact ef1_four_light_alternate_31
  · exact ef1_four_light_short_cases.2.1
  exact ef1_four_light_short_cases.2.2
