import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointBlockTransversalPS
import AFTD.Kb.Tcs.DisjointBlockTransversalW
import AFTD.Kb.Tcs.DisjointBlockTransversalPCandidate

/-!
# disjoint_block_transversal_sharp_rate_two

Topic: combinatorics   Node: e51053d57cdc

Provenance: formalization of a published result. Source: knowledgebase

At block size s = 2, disjoint_block_transversal_p_s 2 equals 1 - Real.sqrt (1 - Real.sqrt (1 / 2)).
-/

/-- At scale s = 2, the sharp candidate rate p_s equals 1 - √(1 - √(1/2)). -/
theorem disjoint_block_transversal_sharp_rate_two :
    disjoint_block_transversal_p_s 2 = 1 - Real.sqrt (1 - Real.sqrt (1 / (2 : ℝ))) := by
  unfold disjoint_block_transversal_p_s disjoint_block_transversal_p_candidate disjoint_block_transversal_W
  simp
  norm_num
  rw [Real.sqrt_eq_rpow]
  rw [Real.sqrt_eq_rpow]
