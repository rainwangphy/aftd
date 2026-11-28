import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.Op2378PetersenGraph

/-!
# op_2378_petersen_graph_basic

Topic: graphs   Node: 950a20279f65

Provenance: helper lemma. step towards op_2378_partial_r_two

The witness graph has exactly the 15 listed edges and is cubic: every vertex has exactly 3 neighbours.
-/

/-- Edge set, edge count and 3-regularity of the Petersen witness graph. -/
theorem op_2378_petersen_graph_basic :
    op_2378_petersen_graph.edgeSet = (↑op_2378_petersen_edges : Set (Sym2 (Fin 10))) ∧
      op_2378_petersen_edges.card = 15 ∧
      ∀ v : Fin 10, Nat.card ↑(op_2378_petersen_graph.neighborSet v) = 3 := by
  have h1 : op_2378_petersen_graph.edgeSet = ↑op_2378_petersen_edges := by
    rw [op_2378_petersen_graph, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff, Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, by revert e; decide⟩
  refine ⟨h1, by decide, ?_⟩
  intro v
  have e : op_2378_petersen_graph.neighborSet v =
      {w | s(v, w) ∈ op_2378_petersen_edges ∧ v ≠ w} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, op_2378_petersen_graph, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe, Set.mem_setOf_eq]
  rw [e, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_ofPred]
  clear e h1
  revert v
  decide
