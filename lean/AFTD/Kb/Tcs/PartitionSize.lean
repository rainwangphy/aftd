import AFTD.Prelude

/-!
# partitionSize

Topic: combinatorics   Node: 6280cc577f7c

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 1

The size of a partition λ : Fin k → ℕ is the sum of its parts, ∑ i : Fin k, λ i.
-/

/-- The size (sum of parts) of a partition. -/
def partitionSize {k : ℕ} (lam : Fin k → ℕ) : ℕ := ∑ i : Fin k, lam i
