import AFTD.Prelude
import AFTD.Kb.Tcs.GraphSaturationNum
import AFTD.Kb.Tcs.IsMaximalMatchingBot
import AFTD.Kb.Tcs.IsMaximalMatching

/-!
# graph_saturation_num_bot

Topic: graphs   Node: 448b7a99fa54

Provenance: helper lemma. folklore

The saturation number of the empty graph on any vertex type is 0.
-/

/-- The saturation number of the empty graph is 0. -/
theorem graph_saturation_num_bot {V : Type*} : graph_saturation_num (⊥ : SimpleGraph V) = 0 := by
  unfold graph_saturation_num
  apply le_antisymm
  · refine le_trans (iInf_le_of_le (⊥ : (⊥ : SimpleGraph V).Subgraph) ?_) bot_le
    refine iInf_le_of_le is_maximal_matching_bot ?_
    simp
  · exact bot_le
