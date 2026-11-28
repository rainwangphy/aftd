import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFreeMax
import AFTD.Kb.Tcs.GridFiveSevenFiftyTwoLayerMasks
import AFTD.Kb.Tcs.GridFiveSevenFiftyTwoWitnessBoxFree
import AFTD.Kb.Tcs.Grid57StackAtMostFiftyTwo
import AFTD.Kb.Tcs.GridBoxFree

/-!
# grid_box_free_max_five_seven_eq_fifty_two

Topic: combinatorics   Node: 33a4f781c6aa

Provenance: original. Related work: arXiv:2611.19635, sections 5 and 6. OP-1867. Experiments 44354 and 44355 construct and independently check the order-three orbit packing.

The maximum number of binary five-by-seven layers that can be stacked without a monochromatic axis-parallel box is exactly fifty-two.
-/

theorem grid_box_free_max_five_seven_eq_fifty_two : grid_box_free_max 5 7 = 52 := by
  have greatest : IsGreatest {n : ℕ | ∃ f : Fin 5 → Fin 7 → Fin n → Bool, grid_box_free f} 52 := by
    refine ⟨⟨_, grid_five_seven_fifty_two_witness_box_free⟩, ?_⟩
    intro n hn
    obtain ⟨f, hf⟩ := hn
    exact grid57_stack_at_most_fifty_two f hf
  exact greatest.csSup_eq
