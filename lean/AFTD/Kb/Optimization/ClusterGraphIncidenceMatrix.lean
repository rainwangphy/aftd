import AFTD.Prelude

/-!
# cluster_graph_incidence_matrix

Topic: integer_programming   Node: 247408d5d9b5

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 3

The 24 × 12 unsigned edge-node incidence matrix R of the cluster graph G on 12 nodes and 24 edges, where each node of a 6-cycle is replaced by a cluster of two twin nodes.
-/

/-- Unsigned edge-node incidence matrix R of the cluster graph G on 12 nodes and 24 edges. -/
def cluster_graph_incidence_matrix : Matrix (Fin 24) (Fin 12) ℝ := Matrix.of fun e v =>
    let j := e.val / 4
    let k := e.val % 4
    let a := k / 2
    let b := k % 2
    let u := 2 * j + a
    let w := 2 * ((j + 1) % 6) + b
    if v.val = u ∨ v.val = w then 1 else 0
