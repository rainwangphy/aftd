import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# spherical_design_lp_values

Topic: combinatorics   Node: 9fcae118aa50

Provenance: formalization of a published result. Source: Hexagon 2612.00434v1, Section 1, admissible polynomials and Theorem 1. The constant coefficient is normalized to one, and the strength p can be any natural number as in arXiv:2612.00830.

For natural numbers d and p take the set of all real y equal to spherical_zonal_series d m f 1 for some natural m and real coefficient sequence f on the natural numbers with f 0 = 1, f k ≤ 0 for p < k ≤ m and spherical_zonal_series d m f z ≥ 0 for every real z with |z| ≤ 1. There is no bound on m.
-/

def spherical_design_lp_values (d p : ℕ) : Set ℝ :=
  {y | ∃ (m : ℕ) (f : ℕ → ℝ), f 0 = 1 ∧
    (∀ k, p < k → k ≤ m → f k ≤ 0) ∧
    (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) ∧
    spherical_zonal_series d m f 1 = y}
