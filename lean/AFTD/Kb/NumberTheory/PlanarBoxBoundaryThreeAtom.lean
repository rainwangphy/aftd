import AFTD.Prelude

/-!
# planar_box_boundary_three_atom

Topic: elementary_number_theory   Node: 3c53fb1774b3

Provenance: helper lemma. step towards planar_box_near_extremal_zero_sum_orbits_euler_product

The boundary three-point atom of length 4m²−2m indexed by k: m²−k(m−1) copies of (-m, -(m−1)), 2m(m−1) copies of (-k, m), and m²+k(m−1) copies of (m, -(m−1)).
-/

/-- The three-point boundary atom of the box carrying the Nat.totient m contribution at deficit 2m. -/
noncomputable def planar_box_boundary_three_atom (m k : ℕ) : Multiset (ℤ × ℤ) := by
  exact Multiset.replicate (m ^ 2 - k * (m - 1)) (-(m : ℤ), -((m : ℤ) - 1)) +
    Multiset.replicate (2 * m * (m - 1)) (-(k : ℤ), (m : ℤ)) +
    Multiset.replicate (m ^ 2 + k * (m - 1)) ((m : ℤ), -((m : ℤ) - 1))
