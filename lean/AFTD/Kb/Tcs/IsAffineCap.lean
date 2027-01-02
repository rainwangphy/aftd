import AFTD.Prelude

/-!
# is_affine_cap

Topic: combinatorics   Node: 7223a27b4390

Provenance: formalization of a published result. Source: arXiv:2612.50041

A subset S of a vector space V over a field F is a cap if no three distinct points of S are collinear.
-/

/-- A subset of an affine space is a cap if no three distinct points are collinear. -/
def is_affine_cap (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : Set V) : Prop :=
  ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ S → x ≠ y → y ≠ z → x ≠ z → ¬ Collinear F ({x, y, z} : Set V)
