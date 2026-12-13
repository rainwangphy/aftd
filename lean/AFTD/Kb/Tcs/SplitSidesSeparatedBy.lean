import AFTD.Prelude

/-!
# split_sides_separated_by

Topic: combinatorics   Node: 9dd4a368464c

Provenance: helper lemma. step towards near_quadratic_packing_two_weakly_compatible_splits

A set S separates the members of a family P of split sides if for all distinct A, B ∈ P, S meets both the disagreement set A ∆ B and the agreement set A ∆ Bᶜ. This is exactly the condition that the traces A ∩ S determine the unordered splits of P, i.e. no two members of P induce the same split on S.
-/

open scoped symmDiff in
/-- A set S separates the split sides of P if it meets the disagreement and the agreement set of every two distinct members. -/
def split_sides_separated_by {n : ℕ} (P : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop := ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ((A ∆ B) ∩ S).Nonempty ∧ ((A ∆ Bᶜ) ∩ S).Nonempty
