import AFTD.Prelude

/-!
# is_permutation_of

Topic: combinatorics   Node: 60cc989420f4

Provenance: formalization of a published result. Source: arXiv:2612.40442:75

A list w of natural numbers is a permutation of the set {1, ..., n} if its length is n, it has no duplicate elements, and all its elements are between 1 and n inclusive.
-/

/-- Predicate asserting that a list is a permutation of the set {1, ..., n}. -/
def is_permutation_of (w : List ℕ) (n : ℕ) : Prop :=
  w.length = n ∧ w.Nodup ∧ w.all (fun x => 1 ≤ x && x ≤ n) = true
