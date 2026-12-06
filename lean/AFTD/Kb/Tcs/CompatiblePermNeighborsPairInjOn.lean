import AFTD.Prelude
import AFTD.Kb.Tcs.CompatiblePermDistinctNeighborsPair
import AFTD.Kb.Tcs.IsCompatiblePermSet
import AFTD.Kb.Tcs.PathNeighbors
import AFTD.Kb.Tcs.AreCompatiblePermutations

/-!
# compatible_perm_neighbors_pair_injOn

Topic: combinatorics   Node: 6b88a78e03da

Provenance: formalization of a published result. Source: arXiv:2611.40762 Lemma 5.4

For every odd integer n ≥ 5, distinct vertices a and b in Fin n, and any pairwise compatible set S of permutations of Fin n satisfying is_compatible_perm_set S, the map fun π => (path_neighbors π a, path_neighbors π b) is injective on (S : Set (Equiv.Perm (Fin n))).
-/

/-- For any pair of distinct vertices in odd dimension n >= 5, the map taking a permutation to its pair of neighbor sets is injective on any compatible set. -/
theorem compatible_perm_neighbors_pair_injOn (n : ℕ) (hn_odd : Odd n) (hn : 5 ≤ n)
    (a b : Fin n) (hab : a ≠ b) (S : Finset (Equiv.Perm (Fin n))) (hS : is_compatible_perm_set S) :
    Set.InjOn (fun π => (path_neighbors π a, path_neighbors π b)) (S : Set (Equiv.Perm (Fin n))) := by
  intro π₁ hπ₁ π₂ hπ₂ h_eq
  by_contra h_ne
  have h_compat := hS hπ₁ hπ₂ h_ne
  have h_dist := compatible_perm_distinct_neighbors_pair n hn_odd hn a b hab h_compat
  exact h_dist h_eq
