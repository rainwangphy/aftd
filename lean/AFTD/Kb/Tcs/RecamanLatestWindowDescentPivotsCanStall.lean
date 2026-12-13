import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.RecamanLatestRunCycleWithoutIsolatedVertex

/-!
# recaman_latest_window_descent_pivots_can_stall

Topic: combinatorics   Node: b87b97563c2d

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Certify the exact latest windows from a cumulative-area table and compute the set of target times covering each descent.

A 38-step walk from zero has twelve latest witness windows. Every descent lies in at least two of them and at most one descent lies in exactly two. Neither a singleton descent column nor a pair of columns with the same two-window support is available.
-/

namespace RecamanDescentPivot
def u : Fin 39 → Int := ![0,1,2,1,0,-1,0,-1,-2,-1,0,1,2,1,2,3,4,3,2,1,2,3,4,3,4,5,6,5,4,3,4,5,6,5,6,5,6,7,8]
def A : Fin 39 → Int := ![0,0,1,3,4,4,3,3,2,0,-1,-1,0,2,3,5,8,12,15,17,18,20,23,27,30,34,39,45,50,54,57,61,66,72,77,83,88,94,101]
def links : List (Fin 39 × Fin 38) := [(7,10),(0,11),(6,13),(12,15),(1,20),(18,21),(22,25),(2,29),(28,31),(16,35),(25,36),(34,37)]
def cover (L : List (Fin 39 × Fin 38)) (d : Fin 38) : Finset (Fin 38) :=
  ((L.filter (fun p => decide (p.1 ≤ d.castSucc ∧ d < p.2))).map Prod.snd).toFinset
theorem step : ∀ i : Fin 38, A i.succ = A i.castSucc + u i.castSucc := by decide +kernel
end RecamanDescentPivot
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem recaman_latest_window_descent_pivots_can_stall :
    ∃ u : Fin 39 → Int, u 0=0 ∧ finite_walk 38 u ∧
      ∃ L : List (Fin 39 × Fin 38), L.length=12 ∧
        (∀ s t, RecamanRunCycle.latest u s t ↔ (s,t) ∈ L) ∧
        ∀ d ∈ finite_walk_down_steps u, 2 ≤ (RecamanDescentPivot.cover L d).card ∧
          ((RecamanDescentPivot.cover L d).card=2 →
            ∀ e ∈ finite_walk_down_steps u, (RecamanDescentPivot.cover L e).card=2 → d=e) := by
  refine ⟨RecamanDescentPivot.u,by decide,?_,RecamanDescentPivot.links,by decide,?_,?_⟩
  · unfold finite_walk
    decide +kernel
  · simp only [RecamanRunCycle.latest,recaman_witness_of_cumulative_areas _ _ RecamanDescentPivot.step]
    decide +kernel
  · unfold finite_walk_down_steps
    decide +kernel
