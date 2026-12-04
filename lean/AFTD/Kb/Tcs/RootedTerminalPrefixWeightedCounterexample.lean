import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.CutRootedBridgePrefixClosedByEdgeStructure
import AFTD.Kb.Tcs.CutRootedBridgePrefixStructure
import AFTD.Kb.Tcs.RootedChainWeightedCountCounterexample
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# rooted_terminal_prefix_weighted_counterexample

Topic: graphs   Node: 0170dc92bd82

Provenance: helper lemma. Exact rooted chain counterexample in experiment 50286, toward OP-2743, arXiv:2612.00029.

A specific 25-vertex rooted chain and a 25-vertex terminal prefix are connected, have the same number of nonroot cut vertices, and have weighted connected-set counts 729 and 730 respectively; the proposed universal terminal-prefix comparison therefore fails.
-/

theorem rooted_terminal_prefix_weighted_counterexample :
    let R := TerminalCore1491.along (CycleCut1491.Word.first 6 (by omega)) 18
    let H := CycleCut1491.Word.close R 2 (by omega)
    let P := TerminalCore1491.along (CycleCut1491.Word.first 7 (by omega)) 18
    Fintype.card H.V = 25 ∧ Fintype.card P.V = 25 ∧
      ((CycleCut1491.cuts H.graph).erase H.root).card = 18 ∧
      ((CycleCut1491.cuts P.graph).erase P.root).card = 18 ∧
      H.graph.Connected ∧ P.graph.Connected ∧
      connected_vertex_subset_count H.graph + 3 * connected_vertex_subset_count_through H.graph H.root <
        connected_vertex_subset_count P.graph + 3 * connected_vertex_subset_count_through P.graph P.root := by
  have hH := cut_rooted_bridge_prefix_closed_by_edge_structure 6 18 (by omega)
  have hP := cut_rooted_bridge_prefix_structure 7 18 (by omega)
  have hobj := rooted_chain_weighted_count_counterexample
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.reduceAdd] using hH.2.2
  · simpa only [Nat.reduceAdd] using hP.2.2
  · simpa only [CycleCut1491.Word.away] using hH.2.1
  · simpa only [CycleCut1491.Word.away] using hP.2.1
  · exact hH.1
  · exact hP.1.1
  · exact hobj
