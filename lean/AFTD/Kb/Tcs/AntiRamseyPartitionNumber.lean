import AFTD.Prelude
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_number

Topic: combinatorics   Node: 99dddcdf1145

Provenance: formalization of a published result. Source: arXiv:2612.30376 Section 3

For any natural number r, ar*(r) is the maximum number of colours in a surjective rainbow-partition-free colouring of the non-empty proper subsets of Fin r.
-/

/-- The anti-Ramsey partition function ar*(r), the maximum number of colours in a rainbow-partition-free colouring of the non-empty proper subsets of Fin r. -/
noncomputable def anti_ramsey_partition_number (r : ℕ) : ℕ := sSup {c : ℕ | ∃ (f : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ Finset.univ} → Fin c),
    Function.Surjective f ∧ is_rainbow_partition_free f}
