import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_height_repair_short_obstruction

Topic: combinatorics   Node: a3c0f73a161e

Provenance: helper lemma.

In a specific sixteen-step walk, four witnessed up-steps have the displayed shortest-window eligible descent sets. The valid previous assignment 10↦7, 11↦6, 13↦12 blocks all repairs that strictly decrease witness height for step 15, while the backward-time path 15↦12↦13↦6↦11↦2 repairs it.
-/

theorem recaman_height_repair_short_obstruction :
    let u : Fin 17 → ℤ := ![0,1,2,1,0,-1,0,-1,-2,-1,0,1,2,1,2,3,4]
    finite_walk 16 u ∧
    (∀ t : Fin 16, (t = 10 ∨ t = 11 ∨ t = 13 ∨ t = 15) →
      u t.succ = u t.castSucc + 1 ∧ ∃ s : Fin 17, finite_walk_witness u s t) ∧
    (∀ t j : Fin 16, (t = 10 ∨ t = 11 ∨ t = 13 ∨ t = 15) →
      ((j < t ∧ u j.succ = u j.castSucc - 1 ∧
        |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
        (∀ s : Fin 17, finite_walk_witness u s t → s ≤ j.castSucc)) ↔
       ((t = 10 ∧ j = 7) ∨ (t = 11 ∧ (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6)) ∨
        (t = 13 ∧ (j = 6 ∨ j = 12)) ∨ (t = 15 ∧ j = 12)))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold finite_walk
    decide
  · intro t ht
    fin_cases t <;>
      first
        | exact absurd ht (by decide)
        | (unfold finite_walk_witness; decide)
  · intro t j ht
    fin_cases t <;>
      first
        | exact absurd ht (by decide)
        | (fin_cases j <;> (unfold finite_walk_witness; decide))
