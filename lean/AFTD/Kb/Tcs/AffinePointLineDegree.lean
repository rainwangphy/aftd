import AFTD.Prelude

/-!
# affine_point_line_degree

Topic: combinatorics   Node: 80950b7f2879

Provenance: formalization of a published result. Source: arXiv:2612.38644 Sec. 2

Given a ring k, a k-module V, a finite set L of affine subspaces of V over k, and a point u in V, the number of affine subspaces in L containing u is the cardinality of the set of ℓ ∈ L such that u ∈ ℓ.
-/

open scoped Classical in
/-- Number of affine subspaces in L containing a given point u. -/
noncomputable def affine_point_line_degree {k : Type*} {V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (L : Finset (AffineSubspace k V)) (u : V) : ℕ :=
  (L.filter fun ℓ => u ∈ ℓ).card
