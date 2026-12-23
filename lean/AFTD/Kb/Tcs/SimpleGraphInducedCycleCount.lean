import AFTD.Prelude

/-!
# simple_graph_induced_cycle_count

Topic: graphs   Node: 6f4651dab1e8

Provenance: formalization of a published result. Source: arXiv:2612.32993 Section 1

For a finite simple graph G and an integer k, simple_graph_induced_cycle_count G k is the number of k-vertex subsets of V(G) whose induced subgraph is isomorphic to the cycle graph C_k.
-/

/-- The number of k-vertex subsets of a finite simple graph G whose induced subgraph is isomorphic to C_k. -/
noncomputable def simple_graph_induced_cycle_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : ℕ := open scoped Classical in
  Finset.card (Finset.filter (fun s : Finset V => Nonempty (G.induce (s : Set V) ≃g SimpleGraph.cycleGraph k)) Finset.univ)
