import AFTD.Prelude

/-!
# is_edge_weight_matrix

Topic: graphs   Node: 74c5100d3d8e

Provenance: formalization of a published result. Source: arXiv:2612.24884

A symmetric matrix W has nonzero off-diagonal entries precisely on the edges of graph G, and zero on non-edges.
-/

/-- A matrix W represents nonzero edge weights on G if it is symmetric and nonzero on off-diagonal entries exactly where G has edges. -/
def is_edge_weight_matrix {V : Type*} (G : SimpleGraph V) (W : Matrix V V ℝ) : Prop :=
  W.transpose = W ∧ ∀ i j, i ≠ j → (W i j ≠ 0 ↔ G.Adj i j)
