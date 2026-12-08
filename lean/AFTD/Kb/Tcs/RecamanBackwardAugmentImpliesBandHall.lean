import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanBackwardAugmentProperty
import AFTD.Kb.Tcs.RecamanShortestBandOneHallProperty
import AFTD.Kb.Tcs.RecamanBackwardAugmentFalse

/-!
# recaman_backward_augment_implies_band_hall

Topic: combinatorics   Node: 9040730fdad1

Provenance: helper lemma.

The backward augmenting-path property implies the shortest-window band-one Hall condition.
-/

theorem recaman_backward_augment_implies_band_hall (h : recaman_backward_augment_property) : recaman_shortest_band_one_hall_property := by
  exact (recaman_backward_augment_false h).elim
