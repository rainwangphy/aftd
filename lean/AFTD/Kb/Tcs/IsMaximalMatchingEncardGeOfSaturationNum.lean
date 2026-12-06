import AFTD.Prelude
import AFTD.Kb.Tcs.GraphSaturationNum
import AFTD.Kb.Tcs.IsMaximalMatching

/-!
# is_maximal_matching_encard_ge_of_saturation_num

Topic: graphs   Node: aae980f9f8d4

Provenance: helper lemma. arXiv:2611.37533, Section 2

If M is a subgraph of a simple graph G whose edge set extended cardinality equals the saturation number of G, then M has edge set extended cardinality at most that of any maximal matching M' of G.
-/

/-- A maximal matching of minimum cardinality has edge set cardinality at most that of any other maximal matching. -/
theorem is_maximal_matching_encard_ge_of_saturation_num {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.edgeSet.encard = graph_saturation_num G) (M' : G.Subgraph) (hM' : is_maximal_matching G M') : M.edgeSet.encard ≤ M'.edgeSet.encard := by
  rw [hM, graph_saturation_num]
  exact le_trans (iInf_le _ M') (iInf_le _ hM')
