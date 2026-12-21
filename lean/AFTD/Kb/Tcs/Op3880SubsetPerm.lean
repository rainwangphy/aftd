import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880BondSwap

/-!
# op3880_subset_perm

Topic: combinatorics   Node: 496096c06733

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

Product of the adjacent bond swaps indexed by S, applied in increasing order of the bond index.
-/

/-- Product of the bond swaps indexed by a Finset of bond indices, in sorted order. -/
def op3880_subset_perm (n : ℕ) (S : Finset ℕ) : Equiv.Perm (Fin n) := (S.sort (· ≤ ·)).foldl (fun p i => p * op3880_bond_swap n i) 1
