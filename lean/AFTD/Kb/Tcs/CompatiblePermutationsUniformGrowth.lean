import AFTD.Prelude
import AFTD.Kb.Tcs.MaxCompatiblePermSetCard
import AFTD.Kb.Tcs.CompatiblePathEvenThreshold

/-!
# compatible_permutations_uniform_growth

Topic: combinatorics   Node: f43b52c4dbaa

Provenance: formalization of a published result. Source: C. Li, C. Riera, P. Sarkar and P. Stănică, On the codebook design for NOMA schemes from bent functions, §1 (10.1007/s12095-026-00899-7), and C. Li, C. Riera and P. Stănică, arXiv:2611.40762, §1, Table 1, Definition 2.5 and Corollary 5.3. AFTD's uniform growth conjecture for their extremal problem. Neither paper is being credited with this precise formulation.

For every natural number L there is a natural number N such that for every natural number n at least N, the maximum cardinality of a pairwise compatible set of permutations of Fin n is at least L. Compatibility of two distinct permutations means that the sum over ZMod 2 of the adjacency matrices of their Hamiltonian paths has rank n when n is even and n − 1 when n is odd.
-/

theorem compatible_permutations_uniform_growth :
    ∀ L : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → L ≤ max_compatible_perm_set_card n := by
  intro L
  let P := Nat.factorial (2 * L + 2)
  let D := 4 * ∏ k ∈ Finset.range (2 * L + 1), (1 + P * k)
  refine ⟨D * (2 * P) + 3, fun n hn => ?_⟩
  by_cases e : Even n
  · exact (compatible_path_even_threshold L n (show D * (2 * P)+2 ≤ n by omega) e).1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp e
  rw [hk]
  exact (compatible_path_even_threshold L (2*k)
    (show D * (2 * P)+2 ≤ 2*k by omega) (even_two_mul _)).2
