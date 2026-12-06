import AFTD.Prelude
import AFTD.Kb.Tcs.IsCompatiblePermSet

/-!
# max_compatible_perm_set_card

Topic: combinatorics   Node: df926af6ed47

Provenance: formalization of a published result. Source: arXiv:2611.40762 Section 1 and Section 5

For any natural number n, max_compatible_perm_set_card n is the maximum cardinality of a pairwise compatible subset of Equiv.Perm (Fin n), defined as the Finset.sup of S.card over all S in (Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))) satisfying is_compatible_perm_set S.
-/

/-- The maximum cardinality of a pairwise compatible set of permutations in S_n. -/
noncomputable def max_compatible_perm_set_card (n : ℕ) : ℕ := open Classical in
  Finset.sup (Finset.filter (is_compatible_perm_set (n := n))
    (Finset.univ : Finset (Finset (Equiv.Perm (Fin n))))) Finset.card
