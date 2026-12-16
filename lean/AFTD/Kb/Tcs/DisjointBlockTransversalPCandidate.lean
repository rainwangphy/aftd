import AFTD.Prelude
import AFTD.Kb.Tcs.DisjointBlockTransversalW

/-!
# disjoint_block_transversal_p_candidate

Topic: combinatorics   Node: 244bff1893ca

Provenance: formalization of a published result. Source: OP-3734

For integers s ≥ 2 and 2 ≤ j ≤ s, the candidate rate for index j is 1 - (1 - √W_j)^(1/j).
-/

/-- The candidate marking rate 1 - (1 - √W_j)^(1/j) determined by width-j queries. -/
noncomputable def disjoint_block_transversal_p_candidate (s j : ℕ) : ℝ := 1 - (1 - Real.sqrt (disjoint_block_transversal_W s j)) ^ (1 / (j : ℝ))
