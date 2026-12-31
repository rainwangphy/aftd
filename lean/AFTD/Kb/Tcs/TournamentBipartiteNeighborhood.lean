import AFTD.Prelude

/-!
# tournament_bipartite_neighborhood

Topic: graphs   Node: db6a4c0caa02

Provenance: formalization of a published result. Source: arXiv:2612.43143, Section 3

For a finite vertex type V, a directed graph T of type Digraph V, a vertex v : V, and a finset S : Finset V of vertices, tournament_bipartite_neighborhood T v S is the finset of all vertices y : V such that T.Adj y v and there exists some x ∈ S such that T.Adj x y.
-/

open scoped Classical in
/-- The neighborhood in N⁻(v) of a subset S ⊆ N⁺(v) in the auxiliary bipartite graph G_v of a tournament. -/
noncomputable def tournament_bipartite_neighborhood {V : Type} [Fintype V]
    (T : Digraph V) (v : V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun y => T.Adj y v ∧ ∃ x ∈ S, T.Adj x y)
