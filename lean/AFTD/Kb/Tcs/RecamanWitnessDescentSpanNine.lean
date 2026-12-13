import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSevenHeightBandCapacity
import AFTD.Kb.Tcs.RecamanHeightBandCoversSpan
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_witness_descent_span_nine

Topic: combinatorics   Node: adecb85c90d9

Provenance: original. Related work: OP-2872, arXiv:2612.03291 §7. Apply the seven-height band inequality one level above the lower endpoint and discard the two bottom rise levels by their nonnegative areas.

The witness–descent inequality holds whenever all vertices lie in a strip of width nine.
-/

theorem recaman_witness_descent_span_nine (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) (a : Int)
    (range : ∀ i, a ≤ u i ∧ u i ≤ a+9) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  apply recaman_height_band_covers_span 7 N a u (fun i => by obtain ⟨_,_⟩ := range i; omega)
  simpa only [show a+1+1=a+2 by omega,show a+1+7=a+(7:Nat)+1 by omega,
    show a+1+8=a+(7:Nat)+2 by omega] using recaman_seven_height_band_capacity N u hu (a+1)
