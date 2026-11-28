import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenSingleDeletionNotColorable
import AFTD.Kb.Tcs.Op2378PetersenNotThreeEdgeColorable
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.Op2378PetersenEdges
import AFTD.Kb.Tcs.Op2378PetersenGraph

/-!
# op_2378_petersen_resistance_lower

Topic: graphs   Node: cad4417a1d1d

Provenance: helper lemma. step towards op_2378_partial_r_two

For any edge set whose deletion leaves the witness 3-edge-colourable, the set has at least two edges.
-/

/-- At least two edges must be deleted to make the Petersen witness graph 3-edge-colourable. -/
theorem op_2378_petersen_resistance_lower :
    ∀ s : Finset (Sym2 (Fin 10)), (↑s : Set (Sym2 (Fin 10))) ⊆ op_2378_petersen_graph.edgeSet →
      (op_2378_petersen_graph.deleteEdges (↑s)).lineGraph.Colorable 3 → 2 ≤ s.card := by
  intro s hs hcol
  by_contra hlt
  push_neg at hlt
  interval_cases h : s.card
  · rw [Finset.card_eq_zero] at h
    subst h
    rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty] at hcol
    exact op_2378_petersen_not_three_edge_colorable hcol
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 h
    have he : e ∈ op_2378_petersen_edges := by
      have := hs (by simp : e ∈ (↑({e} : Finset (Sym2 (Fin 10))) : Set (Sym2 (Fin 10))))
      rw [op_2378_petersen_graph_basic.1] at this
      exact_mod_cast this
    exact op_2378_petersen_single_deletion_not_colorable e he hcol
