import AFTD.Prelude

/-!
# digraph_walk_weight

Topic: graphs   Node: 1ef174404c27

Provenance: formalization of a published result. Source: arXiv:2612.47691

The weight of a walk represented as a list of vertices in a graph is the sum of the weights of the edges between consecutive vertices.
-/

/-- Total weight of a walk given as a list of vertices under an edge weight function. -/
def digraph_walk_weight {α : Type*} (w : α → α → ℝ) (P : List α) : ℝ :=
  match P with
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + digraph_walk_weight w (v :: rest)
