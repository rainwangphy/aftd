import AFTD.Prelude
import AFTD.Kb.Tcs.CutRootedPrefixEqualityForcesEverySize
import AFTD.Kb.Tcs.CutRootedBridgePrefixStructure
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath

/-!
# terminal_prefix_attains_rooted_cardinality_profile

Topic: graphs   Node: ff150eab831a

Provenance: helper lemma. Equality cases of the rooted size-profile bound toward OP-2743, arXiv:2612.00029.

For each effective size a at least two and each number l of nonroot cut vertices, the terminal-prefix graph attains the rooted connected-set lower bound max(1,k−l) at every proper size k.
-/

set_option maxHeartbeats 2000000
open CycleCut1491.Word

theorem terminal_prefix_attains_rooted_cardinality_profile (a l k : ℕ) (ha : 2 ≤ a)
    (hk : 1 ≤ k) (hkn : k < a+l) :
    let P := CutRootTransfer1491.terminalPrefix a ha l
    connected_vertex_subset_count_through_set_of_card P.graph {P.root} k = max 1 (k-l) := by
  dsimp only
  let P := CutRootTransfer1491.terminalPrefix a ha l
  have hs := cut_rooted_bridge_prefix_structure a l ha
  have hg : P.graph.Connected := hs.1.1
  have haway : ((CycleCut1491.cuts P.graph).erase P.root).card = l := hs.2.1
  have hcard : Fintype.card P.V = a+l := hs.2.2
  have hsize : 2 ≤ Fintype.card P.V - ((CycleCut1491.cuts P.graph).erase P.root).card := by
    rw [hcard,haway]
    omega
  have heq : connected_vertex_subset_count_through P.graph P.root =
      1 + (Fintype.card P.V - ((CycleCut1491.cuts P.graph).erase P.root).card).choose 2 +
        ((CycleCut1491.cuts P.graph).erase P.root).card := by
    rw [hcard,haway]
    simpa using CutRootTransfer1491.prefix_count a l ha
  have h := cut_rooted_prefix_equality_forces_every_size P.graph P.root hg hsize heq k hk (by omega)
  simpa only [haway] using h
