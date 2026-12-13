import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSevenHeightBandCapacity
import AFTD.Kb.Tcs.RecamanHeightBandAveraging
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_witness_descent_nine_sevenths

Topic: combinatorics   Node: 7b9d6068707c

Provenance: original. Related work: OP-2872, arXiv:2612.03291v1 §§7 and 9. AFTD finite height-band verification and averaging over integer translates.

In every finite integer unit-step walk, seven times the number of witnessed rises is at most nine times the number of descents.
-/

theorem recaman_witness_descent_nine_sevenths (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) :
    7*(finite_walk_witnessed_up_steps u).card ≤ 9*(finite_walk_down_steps u).card := by
  have cap : ∀ (L : Nat) (w : Fin (L+1) → Int), finite_walk L w → ∀ b : Int,
      ((finite_walk_witnessed_up_steps w).filter (fun t => b+1 ≤ w t.castSucc ∧ w t.castSucc ≤ b+(7:Nat))).card ≤
      ((finite_walk_down_steps w).filter (fun t => b ≤ w t.castSucc ∧ w t.castSucc ≤ b+(7:Nat)+1)).card := by
    intro L w hw b
    simpa only [show ((7:Nat):Int) = (7:Int) from rfl, show b+(7:Int)+1=b+8 by omega] using (recaman_seven_height_band_capacity L w hw b)
  have upper := recaman_height_band_averaging 7 cap N u hu
  omega
