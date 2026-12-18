import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# spherical_zonal_term

Topic: combinatorics   Node: 67a324788cd1

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

The normalized spherical zonal polynomial of degree k in real dimension d at z: the shifted Jacobi polynomial of degree k with equal parameters a=((d:ℝ)−3)/2 evaluated at (1+z)/2, divided by its value at 1.
-/

/-- Single normalized Jacobi mode, the kth summand of spherical_zonal_series. -/
noncomputable def spherical_zonal_term (d k : ℕ) (z : ℝ) : ℝ := let a := ((d : ℝ) - 3) / 2
  (shifted_jacobi_polynomial k a a).eval ((1 + z) / 2) /
    (shifted_jacobi_polynomial k a a).eval 1
