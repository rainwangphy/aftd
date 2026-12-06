import AFTD.Prelude

/-!
# ColoredClique

Topic: combinatorics   Node: 6af155322b48

Provenance: formalization of a published result. Source: arXiv:2612.04750, Section 2

A colored clique consists of an order n ≥ 2 and an edge labeling of the complete graph on Fin n with colors from a palette C_B.
-/

/-- A colored clique consists of an order n ≥ 2 and an edge labeling of the complete graph on Fin n with colors from C_B. -/
structure ColoredClique (C_B : Type*) where
  order : ℕ
  order_ge : 2 ≤ order
  coloring : SimpleGraph.TopEdgeLabeling (Fin order) C_B
