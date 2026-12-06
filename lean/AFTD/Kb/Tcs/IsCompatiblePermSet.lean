import AFTD.Prelude
import AFTD.Kb.Tcs.AreCompatiblePermutations

/-!
# is_compatible_perm_set

Topic: combinatorics   Node: 5d729df1b010

Provenance: formalization of a published result. Source: arXiv:2611.40762 Section 1 and Section 2.2

A finite set S of permutations of Fin n is pairwise compatible, denoted is_compatible_perm_set S, if (S : Set (Equiv.Perm (Fin n))).Pairwise are_compatible_permutations holds.
-/

/-- A set of permutations in S_n is pairwise compatible if all distinct pairs of permutations in the set are compatible. -/
def is_compatible_perm_set {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) : Prop := (S : Set (Equiv.Perm (Fin n))).Pairwise are_compatible_permutations
