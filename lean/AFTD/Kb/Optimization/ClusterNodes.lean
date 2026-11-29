import AFTD.Prelude

/-!
# cluster_nodes

Topic: integer_programming   Node: 2ba2cf69caf0

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 3

For cluster index j ∈ Fin 6, the finite set cluster_nodes j : Finset (Fin 12) consisting of the two vertices in Fin 12 with indices 2 * j.val and 2 * j.val + 1 representing the twin nodes of cluster C_j in the 6-cycle cluster graph.
-/

/-- The two twin nodes in cluster C_j for j ∈ Fin 6. -/
def cluster_nodes (j : Fin 6) : Finset (Fin 12) := {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}
