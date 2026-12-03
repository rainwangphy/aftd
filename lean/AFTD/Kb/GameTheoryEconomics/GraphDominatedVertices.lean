import AFTD.Prelude

/-!
# graph_dominated_vertices

Topic: combinatorial_games   Node: 19be3fe16e57

Provenance: helper lemma. Helper definition for the indicated domination number and the Grundy domination number of arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1.

For a finite graph G on a Fintype V with decidable equality and decidable adjacency and a finite set S : Finset V of vertices, the Finset of vertices dominated by S: all vertices x such that x is in S or some s in S is adjacent to x (the union of the closed neighbourhoods of the members of S).
-/

def graph_dominated_vertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V := Finset.univ.filter (fun x => x ∈ S ∨ ∃ s ∈ S, G.Adj s x)
