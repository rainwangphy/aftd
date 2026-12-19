import AFTD.Prelude

/-!
# digraph_is_mediated

Topic: combinatorics   Node: 866df1d67d29

Provenance: formalization of a published result. Source: arXiv:2612.28217, Definition 2.1

A directed graph D = (V, A) is mediated if for every distinct pair of vertices u, v ∈ V, either (u, v) ∈ A, (v, u) ∈ A, or there exists some w ∈ V with (u, w) ∈ A and (v, w) ∈ A.
-/

/-- A digraph is mediated if every distinct pair of vertices has an edge between them or a common out-neighbour. -/
def digraph_is_mediated {V : Type*} (D : Digraph V) : Prop := ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u ∨ ∃ w : V, D.Adj u w ∧ D.Adj v w
