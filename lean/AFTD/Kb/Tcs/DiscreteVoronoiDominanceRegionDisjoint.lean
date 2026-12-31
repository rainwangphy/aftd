import AFTD.Prelude
import AFTD.Kb.Tcs.DiscreteVoronoiDominanceRegion

/-!
# discrete_voronoi_dominance_region_disjoint

Topic: combinatorics   Node: 2c88f0d19226

Provenance: helper lemma. arXiv:2612.43873 Section 5.2

The discrete Voronoi dominance region D(y, S) is disjoint from the defending set S in the Euclidean plane.
-/

/-- The discrete Voronoi dominance region D(y, S) is disjoint from the defending set S. -/
theorem discrete_voronoi_dominance_region_disjoint
    (y : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Disjoint S (discrete_voronoi_dominance_region y S) := by
  rw [Set.disjoint_left]
  intro x hxS hxD
  have h := hxD x hxS
  rw [dist_self] at h
  exact not_lt_of_ge dist_nonneg h
