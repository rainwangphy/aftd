import AFTD.Prelude

/-!
# simple_graph_separated_cliques

Topic: learning   Node: 94ab3304df6e

Provenance: formalization of a published result. Source: arXiv:2612.36889 Section 1.1 -- Separating Online and Private Learnability Using Random Graphs

Two subsets A and B of vertices in a simple graph G are separated cliques if they are disjoint, both A and B are cliques in G, and no edge in G connects a vertex of A to a vertex of B.
-/

/-- Two sets of vertices A, B in a simple graph G are separated cliques if they are disjoint, each induces a clique, and there are no edges between them. -/
def simple_graph_separated_cliques {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop := Disjoint A B ∧ G.IsClique A ∧ G.IsClique B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
