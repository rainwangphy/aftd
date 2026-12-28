import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourMarkerPaths
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfMarkerTests

/-!
# ef1_four_one_covered_seat

Topic: fair_division   Node: bdd8105de1d1

Provenance: helper lemma. A necessary step toward ef1_four_vacancy_second_round in the campaign on OP-4560, Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Related to Section 6 of https://hexagonmath.org/2612.03439v2.

For every number of items and three arbitrary real-valued set valuations, some available assignment has at least one occupied bundle with a shortening that is also a shortening of a spare in a possibly different available assignment. An available assignment partitions the items into four labeled slots, possibly empty. The three observers take distinct slots, each passing EF1 against all four slots, with at most one deletion in total per comparison from the two bundles. The other slot is spare. A shortening keeps a bundle intact or deletes one item.
-/

open EfVacant in
theorem ef1_four_one_covered_seat {m : ℕ} (v : TripleProfile m) :
    ∃ X R, Available v X R ∧ ∃ i y, Short y (R i) ∧ possible v y := ef1_four_covered_of_marker_tests ef1_four_marker_paths v
