import AFTD.Prelude

/-!
# lattice_dirichlet_form

Topic: quantum_mechanics   Node: 0067f5355c6e

Provenance: helper lemma. step towards lattice_hardy_constant_analytic_in_reciprocal_dimension

The Dirichlet form A(u) = sum over all x in Z^N and all coordinates j of (u(x + e_j) - u(x))^2 of a finitely supported function u on the integer lattice; the numerator of the Rayleigh quotient defining lattice_hardy_constant.
-/

/-- The Dirichlet form (numerator of the Hardy Rayleigh quotient) of a finitely supported function on ℤ^N. -/
noncomputable def lattice_dirichlet_form (N : ℕ) (u : (Fin N → ℤ) →₀ ℝ) : ℝ := ∑' x : Fin N → ℤ, ∑ j : Fin N, (u (x + Pi.single j (1 : ℤ)) - u x) ^ 2
