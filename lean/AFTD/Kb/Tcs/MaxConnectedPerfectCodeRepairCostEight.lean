import AFTD.Prelude
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.LeMaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCostEqOfGeEight

/-!
# max_connected_perfect_code_repair_cost_eight

Topic: graphs   Node: 2be23595be3b

Provenance: original. Related work: Smallest case of Problem 55 of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), which determines M(n) only for n ≤ 7 (M(n) = n−2 for 5 ≤ n ≤ 7) and proves ⌈(2n−1)/3⌉ ≤ M(n) ≤ n−1.

max_connected_perfect_code_repair_cost 8 = 5: over connected graphs of order 8, the largest finite maximum edge repair cost of a perfect code is 5.
-/

theorem max_connected_perfect_code_repair_cost_eight :
    max_connected_perfect_code_repair_cost 8 = 5 := by
  rw [max_connected_perfect_code_repair_cost_eq_of_ge_eight 8 le_rfl]
