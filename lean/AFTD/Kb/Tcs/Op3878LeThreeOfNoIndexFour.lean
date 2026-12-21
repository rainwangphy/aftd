import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaAvoidabilityIndex

/-!
# op_3878_le_three_of_no_index_four

Topic: combinatorics   Node: 1b4bf73e0e6b

Provenance: helper lemma. arXiv:2612.26006 Sec. 6

For any finite type $V$ with decidable equality and any formula $F : Finset (List V)$, if the avoidability index of $F$ is at most four and is not equal to four, then the avoidability index of $F$ is at most three.
-/

/-- If the avoidability index of a formula is at most four and not four, then it is at most three. -/
theorem op_3878_le_three_of_no_index_four (V : Type) [DecidableEq V] [Fintype V] (F : Finset (List V)) (h_cass : formula_avoidability_index F ≤ 4) (h_not_four : formula_avoidability_index F ≠ 4) : formula_avoidability_index F ≤ 3 := by
  revert h_cass h_not_four
  cases formula_avoidability_index F with
  | top => intro h; contradiction
  | coe n =>
    intro h_cass h_not_four
    norm_cast at h_cass h_not_four ⊢
    omega
