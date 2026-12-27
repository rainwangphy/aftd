import AFTD.Prelude

/-!
# subcubic_delete_two_regular_maxDegree_le_one

Topic: graphs   Node: b749b775a0df

Provenance: helper lemma. arXiv:2612.40225 Section 3.2

Let $G$ be a finite simple graph with maximum degree at most 3, and let $C$ be a spanning 2-regular subgraph (a 2-factor) of $G$. Then the graph obtained by deleting the edges of $C$ from $G$ has maximum degree at most 1.
-/

/-- In a subcubic graph, deleting the edges of a 2-regular subgraph yields a graph of maximum degree at most 1 (a matching of chords). -/
lemma subcubic_delete_two_regular_maxDegree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hCG : C ≤ G) (hC2 : C.IsRegularOfDegree 2) (hG3 : G.maxDegree ≤ 3) :
    (G.deleteEdges C.edgeSet).maxDegree ≤ 1 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have h_sub : C.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hCG hw
  have h_nf : (G.deleteEdges C.edgeSet).neighborFinset v = G.neighborFinset v \ C.neighborFinset v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have h_deg : (G.deleteEdges C.edgeSet).degree v =
      ((G.deleteEdges C.edgeSet).neighborFinset v).card :=
    (SimpleGraph.card_neighborFinset_eq_degree (G.deleteEdges C.edgeSet) v).symm
  rw [h_deg, h_nf, Finset.card_sdiff_of_subset h_sub]
  have hG_deg : (G.neighborFinset v).card ≤ 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree v).trans hG3
  have hC_deg : (C.neighborFinset v).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hC2.degree_eq v
  omega
