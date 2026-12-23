import AFTD.Prelude

/-!
# lattice_hardy_denominator

Topic: quantum_mechanics   Node: 238223caa06f

Provenance: helper lemma. step towards lattice_hardy_constant_analytic_in_reciprocal_dimension

The weighted l^2 norm B(u) = sum over x ≠ 0 of u(x)^2 / |x|^2 of a finitely supported function u on the integer lattice, where |x|^2 = sum_j x_j^2; the denominator of the Rayleigh quotient defining lattice_hardy_constant.
-/

/-- The Hardy weight norm (denominator of the Rayleigh quotient) of a finitely supported function on ℤ^N. -/
noncomputable def lattice_hardy_denominator (N : ℕ) (u : (Fin N → ℤ) →₀ ℝ) : ℝ := ∑' x : Fin N → ℤ, if x = 0 then 0 else (u x) ^ 2 / ∑ j : Fin N, ((x j : ℤ) : ℝ) ^ 2
