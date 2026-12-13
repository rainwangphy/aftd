import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas

/-!
# recaman_height_two_rises_exceed_all_lower_descents

Topic: combinatorics   Node: 76cd41b3d1a9

Provenance: original. Related work: OP-2872, arXiv:2612.03291 §7. Supply one earlier time for each of 66 distinct rises, certify the cumulative heights and areas, and count every descent at or below the target height.

A walk of length 275 starting at zero has at least 66 witnessed rises from height two, but just 65 descents in total from all heights at most two.
-/

namespace RecamanUpperBoundary
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def u : Fin 276 → Int := ![0,1,2,1,2,1,2,1,2,1,2,1,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,3,2,3,2,3,2,3,2,3]
def A : Fin 276 → Int := ![0,0,1,3,4,6,7,9,10,12,13,15,16,18,19,19,18,16,13,11,10,10,11,13,16,18,21,23,26,28,31,33,36,38,41,43,44,44,43,41,38,36,35,35,36,38,41,43,46,48,51,53,56,58,61,63,66,68,69,69,68,66,63,61,60,60,61,63,66,68,71,73,76,78,81,83,86,88,91,93,94,94,93,91,88,86,85,85,86,88,91,93,96,98,101,103,106,108,111,113,116,118,119,119,118,116,113,111,110,110,111,113,116,118,121,123,126,128,131,133,136,138,141,143,144,144,143,141,138,136,135,135,136,138,141,143,146,148,151,153,156,158,161,163,166,168,169,169,168,166,163,161,160,160,161,163,166,168,171,173,176,178,181,183,186,188,191,193,194,194,193,191,188,186,185,185,186,188,191,193,196,198,201,203,206,208,211,213,216,218,219,219,218,216,213,211,210,210,211,213,216,218,221,223,226,228,231,233,236,238,241,243,244,244,243,241,238,236,235,235,236,238,241,243,246,248,251,253,256,258,261,263,266,268,269,269,268,266,263,261,260,260,261,263,266,268,271,273,276,278,281,283,286,288,291,293,294,294,293,291,288,286,285,285,286,288,291,293,296,298,301,303,306,308,311,313]
def src : Fin 275 → Fin 276 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,7,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,7,0,13,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,7,0,13,0,35,0,57,0,0,0,0,0,0,0,0,0,0,0,1,0,7,0,13,0,35,0,57,0,79,0,0,0,0,0,0,0,0,0,0,0,7,0,13,0,35,0,57,0,79,0,101,0,0,0,0,0,0,0,0,0,0,0,13,0,35,0,57,0,79,0,101,0,123,0,0,0,0,0,0,0,0,0,0,0,35,0,57,0,79,0,101,0,123,0,145,0,0,0,0,0,0,0,0,0,0,0,57,0,79,0,101,0,123,0,145,0,167,0,0,0,0,0,0,0,0,0,0,0,79,0,101,0,123,0,145,0,167,0,189,0,0,0,0,0,0,0,0,0,0,0,101,0,123,0,145,0,167,0,189,0,211,0,0,0,0,0,0,0,0,0,0,0,123,0,145,0,167,0,189,0,211,0,233,0,0,0,0,0,0,0,0,0,0,0,145,0,167,0,189,0,211,0,233,0,255]
def targets : Finset (Fin 275) := Finset.univ.filter (fun t => src t ≠ 0)
theorem walk : finite_walk 275 u := by unfold finite_walk; decide +kernel
theorem step : ∀ i : Fin 275, A i.succ = A i.castSucc + u i.castSucc := by decide +kernel
theorem target_count : targets.card = 66 := by decide +kernel
theorem readings : ∀ t ∈ targets, u t.castSucc=2 ∧ u t.succ=u t.castSucc+1 ∧
    src t < t.castSucc ∧ u t.castSucc=u (src t)+1 ∧
    A t.castSucc-A (src t)-((t.val:Int)-(src t).val)*u (src t) = -1 := by
  decide +kernel
end RecamanUpperBoundary
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem recaman_height_two_rises_exceed_all_lower_descents :
    ∃ u : Fin 276 → Int, u 0=0 ∧ finite_walk 275 u ∧
      66 ≤ ((finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=2)).card ∧
      ((finite_walk_down_steps u).filter (fun t => u t.castSucc≤2)).card=65 := by
  refine ⟨RecamanUpperBoundary.u,by decide,RecamanUpperBoundary.walk,?_,?_⟩
  · classical
    rw [← RecamanUpperBoundary.target_count]
    apply Finset.card_le_card
    intro t ht
    obtain ⟨h,up,spec⟩ := RecamanUpperBoundary.readings t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,up,RecamanUpperBoundary.src t,
      (recaman_witness_of_cumulative_areas _ _ RecamanUpperBoundary.step _ _).mpr spec⟩,h⟩
  · unfold finite_walk_down_steps
    decide +kernel
