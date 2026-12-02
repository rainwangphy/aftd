import AFTD.Prelude
import AFTD.Kb.Tcs.OrientedGraphExistsNoStableTransversal
import AFTD.Kb.Tcs.OrientedGraphExistsCounterexampleTwenty

/-!
# op_2676_exists_oriented_counterexample_between_six_and_twenty_seven

Topic: graphs   Node: 138311760336

Provenance: formalization of a published result. Source: arXiv:2611.36316 Question 5.5

There exists an integer ℓ with 6 ≤ ℓ ≤ 27 such that oriented_graph_exists_no_stable_transversal ℓ holds.
-/

-- no helpers

/-- OP-2676: Existence of an oriented graph counterexample with maximum path order between 6 and 27. -/
theorem op_2676_exists_oriented_counterexample_between_six_and_twenty_seven : ∃ ℓ : ℕ, 6 ≤ ℓ ∧ ℓ ≤ 27 ∧ oriented_graph_exists_no_stable_transversal ℓ := ⟨20, by norm_num, by norm_num, oriented_graph_exists_counterexample_twenty⟩
