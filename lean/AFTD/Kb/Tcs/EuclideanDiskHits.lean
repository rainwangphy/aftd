import AFTD.Prelude
import AFTD.Kb.Tcs.EuclideanDisk

/-!
# euclidean_disk_hits

Topic: online_algorithms   Node: f0a5521f3d66

Provenance: formalization of a published result. Source: arXiv:2611.31034, Section 1

A point p in ℝ² lies in a Euclidean disk D if its Euclidean distance to the center of D is at most the radius of D.
-/

/-- Predicate asserting that a planar point lies in a closed Euclidean disk. -/
def euclidean_disk_hits (p : EuclideanSpace ℝ (Fin 2)) (D : EuclideanDisk) : Prop := dist p D.center ≤ D.radius
