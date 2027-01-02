import AFTD.Prelude

/-!
# affine_direction_edge

Topic: combinatorics   Node: 100273d9c137

Provenance: formalization of a published result. Source: arXiv:2612.50041, Construction 2.2

Given a field F with decidable equality, an F-module V with decidable equality, a finite set of labels A : Finset F, and vectors x, s : V, the affine direction edge is the Finset of pairs (a, x + a • s) for a in A, defined as A.image (fun a => (a, x + a • s)).
-/

/-- The affine direction hyperedge with direction s and base x over label set A as a Finset. -/
def affine_direction_edge {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (A : Finset F) (x : V) (s : V) : Finset (F × V) :=
  A.image fun a => (a, x + a • s)
