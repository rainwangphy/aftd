import AFTD.Prelude

/-!
# discrete_voronoi_dominance_region

Topic: combinatorics   Node: db816982561f

Provenance: formalization of a published result. Source: arXiv:2612.43873 Section 5

The discrete Voronoi dominance region D(y, S) of a challenger y with respect to a set S of defending locations in the Euclidean plane consists of all points x that are strictly closer to y than to any point in S.
-/

/-- The discrete Voronoi dominance region of challenger y against defending set S in the Euclidean plane. -/
def discrete_voronoi_dominance_region
    (y : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ w ∈ S, dist x y < dist x w}
