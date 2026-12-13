import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_latest_time_ramp_can_have_positive_signed_square

Topic: combinatorics   Node: 1401b844bb04

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Signed-square test in experiment 60073.

A witnessed rise at time 11 with latest source zero can have strictly positive signed square of its time ramp. Thus the subspace spanned by the ramps need not be nonpositive for the quadratic form of the step signs.
-/

theorem recaman_latest_time_ramp_can_have_positive_signed_square :
    ∃ u : Fin 13 → Int, u 0=0 ∧ finite_walk 12 u ∧
      u 12=u 11+1 ∧ finite_walk_witness u 0 11 ∧
      (∀ s, finite_walk_witness u s 11 → s=0) ∧
      (∑ i : Fin 12, (u i.succ-u i.castSucc)*(11-(i.val:Int))^2)=36 := by
  refine ⟨![0,1,2,1,0,-1,0,-1,-2,-1,0,1,2],?_⟩
  unfold finite_walk finite_walk_witness
  decide +kernel
