import AFTD.Prelude

/-!
# affine_point_line_incidences

Topic: combinatorics   Node: 972ddff9e44a

Provenance: formalization of a published result. Source: arXiv:2612.38644 Sec. 1

Given a ring k and a k-module V, the incidence count between a finite subset of points P ⊆ V and a finite subset of affine subspaces L of V over k is the cardinality of the set of pairs (u, ℓ) ∈ P × L such that u ∈ ℓ.
-/

open scoped Classical in
/-- Number of incidences between a finite set of points and a finite set of affine subspaces. -/
noncomputable def affine_point_line_incidences {k : Type*} {V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (P : Finset V) (L : Finset (AffineSubspace k V)) : ℕ :=
  ((P ×ˢ L).filter fun ⟨u, ℓ⟩ => u ∈ ℓ).card
