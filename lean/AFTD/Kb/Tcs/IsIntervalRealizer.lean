import AFTD.Prelude
import AFTD.Kb.Tcs.IsIntervalOrder

/-!
# is_interval_realizer

Topic: combinatorics   Node: ba46112250bd

Provenance: formalization of a published result. Source: scout/2612-49318-poset-dimension-characterizes-bounded-expansion.md:413

An indexed family R of partial orders on α is an interval realizer of a relation r if each R i is an interval order and r is the intersection of the weak orders (R i).le.
-/

/-- An indexed family of partial orders is an interval realizer of r if each is an interval order and their intersection is r. -/
def is_interval_realizer {α : Type*} (r : α → α → Prop) {ι : Type*} (R : ι → PartialOrder α) : Prop :=
  (∀ i, is_interval_order (R i)) ∧
  (∀ x y : α, r x y ↔ ∀ i, (R i).le x y)
