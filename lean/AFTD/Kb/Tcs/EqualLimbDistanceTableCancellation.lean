import AFTD.Prelude
import AFTD.Kb.Tcs.Weight

/-!
# equal_limb_distance_table_cancellation

Topic: graphs   Node: ec4cc2e2b5d2

Provenance: helper lemma. Finite distance table for the equal-limb obstruction related to arXiv:2612.02091v1, Conjecture 4.4.

For the displayed eight-by-eight terminal distance table, the nonzero integer weighting (-1,-2,1,1,3,1,-2,-1) cancels every distance-bin count.
-/

open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace EqualLimbDistanceTable

def distance : Fin 8 → Fin 8 → ℕ := ![
  ![0,4,5,5,3,5,4,2],
  ![4,0,3,3,3,3,2,4],
  ![5,3,0,2,4,2,3,5],
  ![5,3,2,0,4,2,3,5],
  ![3,3,4,4,0,4,3,3],
  ![5,3,2,2,4,0,3,5],
  ![4,2,3,3,3,3,0,4],
  ![2,4,5,5,3,5,4,0]]

def weight : Fin 8 → ℤ := ![-1,-2,1,1,3,1,-2,-1]

end EqualLimbDistanceTable

open Finset EqualLimbDistanceTable in
theorem equal_limb_distance_table_cancellation (d : ℕ) :
    ∑ i : Fin 8, weight i * (((univ : Finset (Fin 8)).filter fun j => distance i j = d).card : ℤ) = 0 := by
  have bounded : ∀ i j, distance i j ≤ 5 := by decide
  by_cases h : d ≤ 5
  · have small : ∀ n : Fin 6,
        ∑ i : Fin 8, weight i * (((univ : Finset (Fin 8)).filter fun j => distance i j = n.val).card : ℤ) = 0 := by decide
    exact small ⟨d, by omega⟩
  · have empty (i : Fin 8) : ((univ : Finset (Fin 8)).filter fun j => distance i j = d) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      have h' := bounded i j
      omega
    simp [empty]
