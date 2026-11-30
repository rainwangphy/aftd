import AFTD.Prelude

/-!
# EuclideanDisk

Topic: online_algorithms   Node: 0322005e5824

Provenance: formalization of a published result. Source: arXiv:2611.31034, Section 1

A closed disk in the Euclidean plane ℝ² specified by its center point and real radius.
-/

/-- A closed Euclidean disk in the real plane specified by its center and radius. -/
structure EuclideanDisk where
  center : EuclideanSpace ℝ (Fin 2)
  radius : ℝ
