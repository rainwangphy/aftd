import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# spherical_zonal_series_eq_sum_term

Topic: combinatorics   Node: a66806184cea

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

The spherical zonal series is the finite sum over k=0..m of b(k) times the normalized kth mode.
-/

/-- Rewrites the series as a sum of single-mode terms. -/
theorem spherical_zonal_series_eq_sum_term (d m : ℕ) (b : ℕ → ℝ) (z : ℝ) :
    spherical_zonal_series d m b z =
      ∑ k ∈ Finset.range (m + 1), b k * spherical_zonal_term d k z := by
  rfl
