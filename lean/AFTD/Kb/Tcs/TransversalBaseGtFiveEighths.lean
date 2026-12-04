import AFTD.Prelude

/-!
# transversal_base_gt_five_eighths

Topic: combinatorics   Node: 1d45b639f9a2

Provenance: helper lemma. Arithmetic for the seven-list obstruction to a proposed induction toward arXiv:2612.00371, Conjecture 8.2.

The constant 1−exp(−1) is strictly greater than 5/8.
-/

theorem transversal_base_gt_five_eighths : (5:ℝ)/8 < 1 - Real.exp (-1) := by
  have h : (8:ℝ)/3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' : (Real.exp 1)⁻¹ < (3:ℝ)/8 := by
    have hh := (inv_lt_inv₀ (Real.exp_pos 1) (show (0:ℝ) < 8/3 by norm_num)).2 h
    norm_num at hh ⊢
    exact hh
  rw [Real.exp_neg]
  linarith
