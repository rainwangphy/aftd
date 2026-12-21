import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# singer_difference_set_two

Topic: combinatorics   Node: 2f3548044325

Provenance: helper lemma. arXiv:2612.23273 Definition 4.3

The subset {0, 1, 3} in ZMod 7 is a difference set with parameters (7, 3, 1), showing that a Singer difference set of order 3 exists in ZMod 7.
-/

/-- The subset {0, 1, 3} is a (7, 3, 1)-difference set in ZMod 7. -/
theorem singer_difference_set_two :
    is_difference_set ({0, 1, 3} : Finset (ZMod 7)) 7 3 1 := by
  refine ⟨rfl, rfl, ?_⟩
  intro g hg
  rw [Finset.filter_congr_decidable _ _ (fun _ => Classical.propDecidable _)]
  revert g hg
  decide
