import AFTD.Prelude

/-!
# is_relatively_complemented

Topic: combinatorics   Node: 5f4735214577

Provenance: formalization of a published result. Source: arXiv:2612.45590 Section 3

A lattice L is relatively complemented if for all x ≤ y ≤ z in L, there exists w ∈ [x, z] such that y ⊔ w = z and y ⊓ w = x.
-/

/-- A lattice is relatively complemented if every interval [x, z] is complemented. -/
def is_relatively_complemented (L : Type*) [Lattice L] : Prop :=
  ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → ∃ w, x ≤ w ∧ w ≤ z ∧ y ⊔ w = z ∧ y ⊓ w = x
