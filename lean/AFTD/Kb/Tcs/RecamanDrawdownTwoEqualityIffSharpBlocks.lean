import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowSaturationIffSharpBlocks
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_drawdown_two_equality_iff_sharp_blocks

Topic: combinatorics   Node: c822c43040ad

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

Among all walks of chronological drawdown at most two, equality in the witness–descent inequality holds exactly for concatenations of a single rise, −+++, and −−++++−+++.
-/

theorem recaman_drawdown_two_equality_iff_sharp_blocks (w : List Bool)
    (depth : ∀ i j, i≤ j → RecamanSharp.path w i ≤ RecamanSharp.path w j+2) :
    (finite_walk_witnessed_up_steps (RecamanSharp.path w)).card=(finite_walk_down_steps (RecamanSharp.path w)).card ↔
    ∃ bs : List (Option Bool), bs.flatMap recaman_extended_sharp_block=w := by
  rw [←RecamanEquality.all_shallow _ depth]
  exact recaman_shallow_saturation_iff_sharp_blocks w
