import AFTD.Prelude

/-!
# is_partial_spread

Topic: combinatorics   Node: eb2bba71040e

Provenance: formalization of a published result. Source: arXiv:2612.03583 Section 1

For an arbitrary field F and an arbitrary vector space V over F, a finite family ℱ of F-submodules of V is a partial k-spread if every member has dimension (Module.finrank F) equal to k and any two distinct members are disjoint (Disjoint U W).
-/

/-- A family of k-dimensional subspaces in an arbitrary vector space is a partial k-spread if any two distinct members intersect trivially. -/
def is_partial_spread {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (k : ℕ) (ℱ : Finset (Submodule F V)) : Prop :=
  (∀ U ∈ ℱ, Module.finrank F U = k) ∧
  (∀ U ∈ ℱ, ∀ W ∈ ℱ, U ≠ W → Disjoint U W)
