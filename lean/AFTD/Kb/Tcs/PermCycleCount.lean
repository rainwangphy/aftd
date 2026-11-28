import AFTD.Prelude

/-!
# perm_cycle_count

Topic: combinatorics   Node: bb2239f3f3a7

Provenance: formalization of a published result. Source: arXiv:2611.33575 Section 1 and Section 8

The number of cycles of a permutation σ of {0, ..., n-1}, counting fixed points as cycles of length 1, is the number of nontrivial cycles plus n minus the sum of the lengths of the nontrivial cycles.
-/

/-- Total number of disjoint cycles of a permutation on Fin n, including fixed points. -/
def perm_cycle_count {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := Multiset.card (Equiv.Perm.cycleType σ) + (n - Multiset.sum (Equiv.Perm.cycleType σ))
