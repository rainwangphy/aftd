import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas

/-!
# recaman_latest_run_cycle_without_isolated_vertex

Topic: combinatorics   Node: eaebe04da895

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Negative test of the isolated-vertex charging scheme for latest witness cycles. The continuation was found by breadth-first search on height and signed area in experiments 60041 and 60043.

In a 95-step integer sign walk from zero, the edges from the run containing the latest witness to the run of its witnessed rise are precisely the listed pairs. Runs are indexed by the number of earlier descents, counting empty runs. The component on 0, 6, 7, 10, 11, 12 contains a cycle, yet every run from 0 to 12 occurs in an edge of the graph.
-/

namespace RecamanRunCycle
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- The number of preceding descents, recovered from elapsed time and displacement. -/
def runIndex {N : Nat} (u : Fin (N+1) → Int) (i : Fin (N+1)) : Nat :=
  ((i.val:Int)+u 0-u i).toNat/2

def latest {N : Nat} (u : Fin (N+1) → Int) (s : Fin (N+1)) (t : Fin N) : Prop :=
  u t.succ=u t.castSucc+1 ∧ finite_walk_witness u s t ∧
    ∀ r, finite_walk_witness u r t → r ≤ s

def edge {N : Nat} (u : Fin (N+1) → Int) (j k : Nat) : Prop :=
  ∃ s t, latest u s t ∧ (runIndex u s, runIndex u t.castSucc)=(j,k)

def height : Fin 96 → Int := ![0,1,2,1,0,-1,0,-1,0,1,2,1,2,3,2,1,2,3,4,5,4,5,4,3,2,3,4,5,4,5,6,7,6,5,4,3,2,3,2,3,4,5,6,5,4,5,4,3,2,1,0,-1,-2,-3,-4,-5,-6,-7,-8,-9,-10,-11,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,8,7,6,5,4,5,4,3,2,1,2,3]
def area : Fin 96 → Int := ![0,0,1,3,4,4,3,3,2,2,3,5,6,8,11,13,14,16,19,23,28,32,37,41,44,46,49,53,58,62,67,73,80,86,91,95,98,100,103,105,108,112,117,123,128,132,137,141,144,146,147,147,146,144,141,137,132,126,119,111,102,92,81,69,58,48,39,31,24,18,13,9,6,4,3,3,4,6,9,13,18,24,31,39,48,56,63,69,74,78,83,87,90,92,93,95]

def links : List (Fin 96 × Fin 95) :=
  [(6,9),(1,16),(14,17),(13,20),(2,25),(23,26),(18,29),(27,30),
   (37,40),(22,41),(61,64),(4,75),(3,94)]

theorem walk : finite_walk 95 height := by unfold finite_walk; decide +kernel
theorem step : ∀ i : Fin 95, area i.succ=area i.castSucc+height i.castSucc := by decide +kernel

theorem exactLinks : ∀ s : Fin 96, ∀ t : Fin 95, latest height s t ↔ (s,t) ∈ links := by
  simp only [latest, recaman_witness_of_cumulative_areas height area step]
  decide +kernel

def endpoints (p : Fin 96 × Fin 95) : Nat × Nat :=
  (runIndex height p.1,runIndex height p.2.castSucc)

theorem computeEdges : links.map endpoints =
    [(3,4),(0,7),(6,7),(5,8),(0,11),(10,11),(7,12),(11,12),
     (17,18),(9,18),(36,37),(2,37),(1,46)] := by decide +kernel
end RecamanRunCycle

theorem recaman_latest_run_cycle_without_isolated_vertex :
    ∃ u : Fin 96 → Int, u 0 = 0 ∧ finite_walk 95 u ∧
      ∀ j k : Nat, RecamanRunCycle.edge u j k ↔
        (j,k) ∈ ([(3,4),(0,7),(6,7),(5,8),(0,11),(10,11),(7,12),(11,12),
          (17,18),(9,18),(36,37),(2,37),(1,46)] : List (Nat × Nat)) := by
  refine ⟨RecamanRunCycle.height,by decide,RecamanRunCycle.walk,?_⟩
  intro j k
  rw [← RecamanRunCycle.computeEdges,List.mem_map]
  constructor
  · rintro ⟨s,t,h,eq⟩
    exact ⟨(s,t),(RecamanRunCycle.exactLinks s t).mp h,eq⟩
  · rintro ⟨⟨s,t⟩,h,eq⟩
    exact ⟨s,t,(RecamanRunCycle.exactLinks s t).mpr h,eq⟩
