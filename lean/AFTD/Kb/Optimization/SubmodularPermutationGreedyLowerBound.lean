import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.Optimization.SubmodularCommonLowerBoundSignSweepPermutationGreedy
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.Optimization.SubmodularPermutationGreedy

/-!
# submodular_permutation_greedy_lower_bound

Topic: submodular   Node: 78752faeacc5

Provenance: helper lemma. arXiv:2612.43047 Lemma 3.4

For any function f : Finset (Fin n) → ℝ satisfying is_submodular f and any permutation π : Equiv.Perm (Fin n), f (submodular_permutation_greedy f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0.
-/

/-- Lower bound on the output value of PermutationGreedy. -/
theorem submodular_permutation_greedy_lower_bound {n : ℕ} (f : Finset (Fin n) → ℝ) (hf : is_submodular f)
    (π : Equiv.Perm (Fin n)) :
    f (submodular_permutation_greedy f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 := (submodular_common_lower_bound_sign_sweep_permutation_greedy f hf π).2
