import AFTD.Prelude
import AFTD.Kb.Tcs.ModularExactSubsetSumCount

/-!
# op_4789_count_one_two

Topic: combinatorics   Node: 6a75560e301a

Provenance: helper lemma. scout/2612-47194-radius-and-enumeration-of-modular-subset-sum-sets-near-powe.md

For shift $t = 1$ and $n = 2$, the number of 2-element subsets of $\\mathbb{Z}/5\\mathbb{Z}$ with distinct modular subset sums equals 4.
-/

/-- Exact count F_1(2) = 4 of 2-element subsets of ZMod 5 with distinct subset sums. -/
theorem op_4789_count_one_two :
    modular_exact_subset_sum_count 1 2 = 4 := by
  rfl
