import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_earliest_greedy_short_obstruction

Topic: combinatorics   Node: e46ad770eebb

Provenance: helper lemma.

A twenty-two-step walk has exactly five witnessed up-steps with the displayed eligible-descent sets. Chronological earliest-available matching chooses 0, 7, 4, 18 and then fails at 21, even though the assignments 3↦0, 10↦7, 11↦5, 19↦4, 21↦18 give a full matching.
-/

theorem recaman_earliest_greedy_short_obstruction :
    let u : Fin 23 → ℤ := ![0,-1,0,1,2,1,0,-1,-2,-1,0,1,2,3,4,5,6,5,4,3,4,5,6]
    finite_walk 22 u ∧
    (∀ t : Fin 22,
      (u t.succ = u t.castSucc + 1 ∧ ∃ s : Fin 23, finite_walk_witness u s t) ↔
        (t = 3 ∨ t = 10 ∨ t = 11 ∨ t = 19 ∨ t = 21)) ∧
    (∀ t j : Fin 22, (t = 3 ∨ t = 10 ∨ t = 11 ∨ t = 19 ∨ t = 21) →
      ((j < t ∧ u j.succ = u j.castSucc - 1 ∧
        |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
        (∀ s : Fin 23, finite_walk_witness u s t → s ≤ j.castSucc)) ↔
       ((t = 3 ∧ j = 0) ∨ (t = 10 ∧ j = 7) ∨
        (t = 11 ∧ (j = 0 ∨ j = 4 ∨ j = 5 ∨ j = 6)) ∨
        (t = 19 ∧ (j = 4 ∨ j = 18)) ∨ (t = 21 ∧ j = 18)))) := by
  intro u
  unfold finite_walk finite_walk_witness
  decide
