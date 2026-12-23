import AFTD.Prelude

/-!
# lattice_graph_laplacian

Topic: quantum_mechanics   Node: a5dc51047f70

Provenance: helper lemma. step towards lattice_hardy_constant_analytic_in_reciprocal_dimension

The graph Laplacian of the nearest-neighbour lattice graph on ℤ^N, acting on a function g by (L g)(x) = sum over j of (2 g(x) - g(x + e_j) - g(x - e_j)).
-/

/-- The degree-2N graph Laplacian of the nearest-neighbour lattice ℤ^N. -/
noncomputable def lattice_graph_laplacian (N : ℕ) (g : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ := ∑ j : Fin N, (2 * g x - g (x + Pi.single j (1 : ℤ)) - g (x - Pi.single j (1 : ℤ)))
