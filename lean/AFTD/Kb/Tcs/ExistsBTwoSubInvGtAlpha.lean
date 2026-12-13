import AFTD.Prelude

/-!
# exists_b_two_sub_inv_gt_alpha

Topic: approximation   Node: 12b3ef1e0c6e

Provenance: helper lemma. arXiv:2612.11343 Theorem C.1

For every real number α < 2, there exists a positive integer b such that α < 2 - 1 / (b + 1).
-/

/-- Choice of integer parameter b such that 2 - 1/(b+1) strictly exceeds α. -/
lemma exists_b_two_sub_inv_gt_alpha (α : ℝ) (hα : α < 2) :
    ∃ b : ℕ, 0 < b ∧ α < 2 - 1 / (b + 1 : ℝ) := by
  have hpos : 0 < 2 - α := sub_pos.mpr hα
  rcases exists_nat_one_div_lt hpos with ⟨n, hn⟩
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hle : 1 / (↑(n + 1) + 1 : ℝ) < 1 / (↑n + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  linarith
