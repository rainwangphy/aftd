import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermutationGreedyState

/-!
# submodular_permutation_greedy

Topic: submodular   Node: 70b0cf4fdec6

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.1, Algorithm 1

For a function f : Finset (Fin n) → ℝ and a permutation π : Equiv.Perm (Fin n), submodular_permutation_greedy f π is defined as submodular_permutation_greedy_state f π n.
-/

/-- The output set of PermutationGreedy along a permutation. -/
noncomputable def submodular_permutation_greedy {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) := submodular_permutation_greedy_state f π n
