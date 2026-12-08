import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_extreme_height_matching_obstruction

Topic: combinatorics   Node: ebbe774b285e

Provenance: helper lemma.

A sixteen-step sign walk has three witnessed up-steps whose shortest windows admit only two distinct down-steps at height exactly one above or below the up-step. Thus using only the two extreme heights cannot provide a matching, even though the full one-unit band can.
-/

theorem recaman_extreme_height_matching_obstruction :
    let u : Fin 17 → ℤ := ![0,1,0,1,0,1,0,-1,-2,-1,0,1,2,1,2,3,4]
    finite_walk 16 u ∧
    (∀ t : Fin 16, (t = 11 ∨ t = 13 ∨ t = 15) →
      u t.succ = u t.castSucc + 1 ∧ ∃ s : Fin 17, finite_walk_witness u s t) ∧
    (∀ j t : Fin 16, (t = 11 ∨ t = 13 ∨ t = 15) → j < t →
      u j.succ = u j.castSucc - 1 → |u j.castSucc - u t.castSucc| = (1 : ℤ) →
      (∀ s : Fin 17, finite_walk_witness u s t → s ≤ j.castSucc) → j = 6 ∨ j = 12) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [finite_walk]
    decide
  · simp only [finite_walk_witness]
    decide
  · simp only [finite_walk_witness]
    decide
