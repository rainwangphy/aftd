import AFTD.Prelude

/-!
# tree_graph_state_broom_tilt

Topic: quantum_mechanics   Node: b1ae49f6d27c

Provenance: helper lemma. step towards tree_graph_state_x_measurement_probability_envelope

For natural numbers n and m with 2m ≤ n, a real number r and an index i : Fin n, the broom tilt assigns -r to the path vertices i < 2m and +r to the surplus leaves i ≥ 2m.
-/

/-- The real tilt configuration of the broom B(n,m): -r on the 2m path vertices, +r on the n-2m surplus leaves. -/
def tree_graph_state_broom_tilt (n m : ℕ) (r : ℝ) (i : Fin n) : ℂ := if 2 * m ≤ i.val then (r : ℂ) else (-r : ℂ)
