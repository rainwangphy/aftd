import AFTD.Prelude

/-!
# BoundingBox

Topic: algorithms   Node: ddb5ad51cf7b

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 1.1, Complete Rectangulations are no Easier to Guard

A structure BoundingBox (α : Type*) representing a 2D axis-aligned bounding box with four fields of generic type α: xmin, xmax, ymin, and ymax.
-/

/-- A structure BoundingBox parameterized by a generic type α containing fields xmin, xmax, ymin, and ymax. -/
structure BoundingBox (α : Type*) where
  xmin : α
  xmax : α
  ymin : α
  ymax : α
  deriving DecidableEq, Repr
