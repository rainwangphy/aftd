import AFTD.Prelude

/-!
# tree_graph_state_extremal_graph

Topic: quantum_mechanics   Node: be2054dc2189

Provenance: formalization of a published result. Source: arXiv:2612.15830; OP-3622

The extremal graph D_n on Fin n is the path graph on 0, …, n-1 when n is even, and for odd n is the path on 0, …, n-2 with the extra vertex n-1 attached to vertex 1.
-/

/-- The extremal path or fork graph D_n on Fin n. -/
def tree_graph_state_extremal_graph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v =>
    if Even n then
      u.val + 1 = v.val
    else
      (u.val + 1 = v.val ∧ v.val < n - 1) ∨ (u.val = 1 ∧ v.val = n - 1)
