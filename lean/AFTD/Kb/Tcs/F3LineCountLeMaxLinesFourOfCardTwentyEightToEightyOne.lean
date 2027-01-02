import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineDimensionTwentyEightToEightyOne
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3LineCount

/-!
# f3_line_count_le_max_lines_four_of_card_twenty_eight_to_eighty_one

Topic: combinatorics   Node: 13cff3ba49dd

Provenance: formalization of a published result. Source: arXiv:2612.49715 ("Kaplan's conjecture on lines in F_3^n for at most 27 points: a machine-verified proof with AIProver"), Sec. 6, paragraph 2

For every integer m with 28 ≤ m and m ≤ 81, every integer n ≥ 5, and every subset S of (ℤ/3ℤ)^n with cardinality m, the number of lines contained in S is at most f3_max_lines 4 m.
-/

/-- Every m-point ternary set in dimension n ≥ 5 with 28 ≤ m ≤ 81 has at most f3_max_lines 4 m lines. -/
theorem f3_line_count_le_max_lines_four_of_card_twenty_eight_to_eighty_one (m n : ℕ) (hm_ge : 28 ≤ m) (hm_le : m ≤ 81) (hn : 5 ≤ n) (S : Finset (Fin n → ZMod 3)) (hs : S.card = m) : f3_line_count S ≤ f3_max_lines 4 m := by
  have h1 : f3_line_count S ≤ f3_max_lines n m := by
    subst hs
    dsimp [f3_max_lines]
    apply Finset.le_sup
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ S, rfl⟩
  rw [f3_line_dimension_twenty_eight_to_eighty_one m n hm_ge hm_le hn] at h1
  exact h1
