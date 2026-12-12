import AFTD.Prelude

/-!
# bipartite_five_common_neighbor_graph

Topic: graphs   Node: 9498d5708682

Provenance: original. Related work: scout/2611-26556-edge-cuts-of-bounded-degree-in-sparse-graphs.md

Given a simple graph G on the disjoint union of finite types H and L, the five-common-neighbor graph on H is the simple graph where two distinct vertices u and v of H are adjacent if and only if they share at least five common neighbors in G.
-/

open scoped Classical in
/-- The simple graph on H whose edges connect distinct vertices with at least five common neighbors in G. -/
def bipartite_five_common_neighbor_graph {H L : Type*} [Fintype H] [Fintype L]
    (G : SimpleGraph (H ⊕ L)) : SimpleGraph H := {
  Adj := fun u v => u ≠ v ∧ 5 ≤ (G.neighborFinset (Sum.inl u) ∩ G.neighborFinset (Sum.inl v)).card
  symm := ⟨fun {u v} h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩
}
