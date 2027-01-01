import AFTD.Prelude

/-!
# is_induced_complete_bipartite

Topic: general_equilibrium   Node: 25a8ca11fada

Provenance: formalization of a published result. Source: arXiv:2612.44645 Section 5.1

For a simple graph G on type V and a finite subset of vertices C : Finset V, is_induced_complete_bipartite G C asserts that there exist natural numbers a and b with 1 ≤ a and 1 ≤ b such that the induced subgraph of G on C (viewed as a set) is isomorphic to the complete bipartite graph completeBipartiteGraph (Fin a) (Fin b).
-/

/-- A vertex subset induces a complete bipartite graph with non-empty parts. -/
def is_induced_complete_bipartite {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop := ∃ (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ Nonempty (G.induce (C : Set V) ≃g completeBipartiteGraph (Fin a) (Fin b))
