import AFTD.Prelude

/-!
# is_interval_order

Topic: combinatorics   Node: 1474deed8ef7

Provenance: formalization of a published result. Source: Fishburn (1970)

A partial order P on a type α is an interval order if it contains no induced 2+2, meaning that for all x, y, z, w : α, if x < y and z < w then x < w or z < y.
-/

/-- A partial order is an interval order if it contains no induced 2+2. -/
def is_interval_order {α : Type*} (P : PartialOrder α) : Prop :=
  ∀ x y z w : α, P.lt x y → P.lt z w → P.lt x w ∨ P.lt z y
