import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost

/-!
# perfect_code_edge_repair_cost_le_max

Topic: graphs   Node: f74d9f1577d2

Provenance: helper lemma. Sanity lemma for the definitions of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) used to state OP-2848.

For a graph G on V, a set C and an edge e of G, the single-edge repair cost r(G, C; e) is at most the maximum edge repair cost R(G, C).
-/

theorem perfect_code_edge_repair_cost_le_max {V : Type*} (G : SimpleGraph V) (C : Set V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) :
    perfect_code_edge_repair_cost G C e ≤ perfect_code_max_edge_repair_cost G C := by
  unfold perfect_code_max_edge_repair_cost
  exact le_iSup₂ (f := fun (e : Sym2 V) (_ : e ∈ G.edgeSet) => perfect_code_edge_repair_cost G C e) e he
