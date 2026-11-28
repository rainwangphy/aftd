import AFTD.Prelude

/-!
# perm_reflection_length

Topic: combinatorics   Node: 09b44f5283ae

Provenance: formalization of a published result. Source: arXiv:2611.33575 Section 1

The reflection length of a permutation σ of {0, ..., n-1} is the sum of the lengths of the nontrivial cycles minus the number of nontrivial cycles.
-/

/-- Reflection length ℓ'(σ) of a permutation on Fin n. -/
def perm_reflection_length {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := Multiset.sum (Equiv.Perm.cycleType σ) - Multiset.card (Equiv.Perm.cycleType σ)
