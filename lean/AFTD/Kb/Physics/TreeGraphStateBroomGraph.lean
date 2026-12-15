import AFTD.Prelude

/-!
# tree_graph_state_broom_graph

Topic: quantum_mechanics   Node: 6e174df8c51b

Provenance: helper lemma. step towards tree_graph_state_x_measurement_probability_envelope

For natural numbers n and m with 2m ≤ n, the n-vertex broom B(n,m) on Fin n is the graph with the path edges u--(u+1) for v < 2m (a path on 0, ..., 2m-1) together with the edges joining vertex 1 to every surplus vertex 2m, ..., n-1.
-/

/-- The n-vertex broom B(n,m): a path on 0,...,2m-1 with every surplus vertex 2m,...,n-1 attached to vertex 1. -/
def tree_graph_state_broom_graph (n m : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v =>
    (u.val + 1 = v.val ∧ v.val < 2 * m) ∨ (u.val = 1 ∧ 2 * m ≤ v.val)
