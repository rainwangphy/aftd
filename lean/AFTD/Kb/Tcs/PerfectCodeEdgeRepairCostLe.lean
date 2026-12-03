import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# perfect_code_edge_repair_cost_le

Topic: graphs   Node: faf0b2eba086

Provenance: helper lemma. Sanity lemma for the definitions of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) used to state OP-2848.

For a graph G on V, sets C, D of vertices and e : Sym2 V, if D is a perfect code of G with e deleted, then the single-edge repair cost r(G, C; e) is at most the extended cardinality of the symmetric difference of C and D.
-/

theorem perfect_code_edge_repair_cost_le {V : Type*} (G : SimpleGraph V) (C D : Set V) (e : Sym2 V)
    (hD : is_perfect_code (G.deleteEdges {e}) D) :
    perfect_code_edge_repair_cost G C e ≤ (symmDiff C D).encard := by
  unfold perfect_code_edge_repair_cost
  exact iInf₂_le D hD
