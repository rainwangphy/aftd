import AFTD.Prelude

/-!
# magic_rectangle_subsets

Topic: quantum   Node: aa6d2f14fe41

Provenance: formalization of a published result. Source: arXiv:2612.01489 Section 3

For a natural number n, the finset of all non-empty proper subsets of the finite type Fin n, defined by filtering the powerset of Finset.univ for elements T satisfying T.Nonempty and T ≠ Finset.univ.
-/

/-- The set of nonempty proper subsets of Fin n. -/
def magic_rectangle_subsets (n : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powerset.filter fun T => T.Nonempty ∧ T ≠ Finset.univ
