import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880SubsetPerm

/-!
# op3880_layer_dist

Topic: combinatorics   Node: ae42ca7a37ec

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

The distribution of a single fair matching layer M: each subset of M is chosen with probability 2^{-|M|}, and its product of bond swaps gives the resulting permutation.
-/

/-- Distribution of one fair parallel matching layer. -/
def op3880_layer_dist (n : ℕ) (M : Finset ℕ) (σ : Equiv.Perm (Fin n)) : ℚ := ((M.powerset.filter (fun S => op3880_subset_perm n S = σ)).card : ℚ) / (2 ^ M.card : ℚ)
