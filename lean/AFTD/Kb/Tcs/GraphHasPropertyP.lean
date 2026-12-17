import AFTD.Prelude

/-!
# graph_has_property_p

Topic: graphs   Node: f10a031a058f

Provenance: formalization of a published result. Source: arXiv:2612.24884 Definition 1.1

A finite simple graph G has property (P) if there exists an invertible real symmetric matrix A whose off-diagonal nonzero entries correspond to the adjacency relation of G, such that all diagonal entries of its inverse matrix are zero.
-/

/-- A finite simple graph has property (P) if there exists a real symmetric invertible matrix whose non-zero off-diagonal entries correspond to the edges of the graph, and whose inverse has zero diagonal. -/
def graph_has_property_p {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ A : Matrix V V ℝ,
    Matrix.transpose A = A ∧
    (∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) ∧
    IsUnit A ∧
    ∀ i, A⁻¹ i i = 0
