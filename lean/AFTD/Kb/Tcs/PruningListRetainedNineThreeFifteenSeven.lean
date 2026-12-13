import AFTD.Prelude
import AFTD.Kb.Tcs.PruningListRetained
import AFTD.Kb.Tcs.PruningListSize
import AFTD.Kb.Tcs.PruningListSite
import AFTD.Kb.Tcs.GreedyPrunedRoots

/-!
# pruning_list_retained_nine_three_fifteen_seven

Topic: graphs   Node: 39396d01f4fd

Provenance: helper lemma. Sanity instance of the list construction used to state OP-3543.

pruning_list_retained 9 3 15 7 holds: for D = 9, Δ = 3, K = 15 the pruned tree with s = 7 attached roots is in the list (while s = 8 = (D - 1)(Δ - 2) is not, so the list member is not the fully pruned caterpillar).
-/

/-- The list is nonempty at D = 9, Δ = 3, K = 15 through s = 7. -/
theorem pruning_list_retained_nine_three_fifteen_seven : pruning_list_retained 9 3 15 7 := by
  unfold pruning_list_retained; decide
