import AFTD.Prelude
import AFTD.Kb.Tcs.IsPermutationOf
import AFTD.Kb.Tcs.AvoidsPattern
import AFTD.Kb.Tcs.InsertPermutation

/-!
# has_extendable_avoiders

Topic: combinatorics   Node: ca66f7b77e14

Provenance: formalization of a published result. Source: arXiv:2612.40442:99

A pattern σ has the extendable avoiders property if for every permutation π of {1, ..., m} that avoids σ and every j between 1 and m + 1, there exists an insertion position k ≤ m such that the permutation obtained by inserting j at position k into π avoids σ.
-/

/-- The extendable avoiders property for a permutation pattern σ. -/
def has_extendable_avoiders (σ : List ℕ) : Prop :=
  ∀ (m : ℕ) (π : List ℕ),
    is_permutation_of π m →
    avoids_pattern σ π = true →
    ∀ j, 1 ≤ j → j ≤ m + 1 →
      ∃ k ≤ m, avoids_pattern σ (insert_permutation π j k) = true
