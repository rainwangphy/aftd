import AFTD.Prelude

/-!
# matroid_is_simple

Topic: combinatorics   Node: c20cbf85bb26

Provenance: formalization of a published result. Source: James Oxley, Matroid Theory, Oxford University Press, 2011, Section 1.1

A matroid $M$ is simple if every circuit of $M$ has at least 3 elements, which is equivalent to having no loops and no parallel elements.
-/

/-- A matroid is simple if every circuit has at least 3 elements (no loops and no parallel pairs). -/
def matroid_is_simple {α : Type*} (M : Matroid α) : Prop := ∀ C, M.IsCircuit C → 3 ≤ C.encard
