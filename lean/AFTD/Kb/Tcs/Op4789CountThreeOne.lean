import AFTD.Prelude
import AFTD.Kb.Tcs.ModularExactSubsetSumCount

/-!
# op_4789_count_three_one

Topic: combinatorics   Node: 0725bc2b000b

Provenance: helper lemma. scout/2612-47194-radius-and-enumeration-of-modular-subset-sum-sets-near-powe.md

For shift $t = 3$ and $n = 1$, the number of 1-element subsets of $\\mathbb{Z}/5\\mathbb{Z}$ with distinct modular subset sums equals 4.
-/

/-- Exact count F_3(1) = 4 of 1-element subsets of ZMod 5 with distinct subset sums. -/
theorem op_4789_count_three_one :
    modular_exact_subset_sum_count 3 1 = 4 := by
  rfl
