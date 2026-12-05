import AFTD.Prelude

/-!
# RootInsertionCorrected.observed

Topic: combinatorics   Node: fc30e8cdc1bd

Provenance: helper lemma. step towards finite_rooted_two_time_corrected_insertion

The size function with its value on the empty set replaced by one, for the two-time histogram.
-/

/-- Observed size, with the empty set corrected to 1. -/
def RootInsertionCorrected.observed {n : ℕ} (g : Finset (Fin n) → ℕ) (S : Finset (Fin n)) : ℕ := if S = ∅ then 1 else g S
