import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_valley_deletion_loses_two_witnesses

Topic: combinatorics   Node: da788f7d45ba

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

There is a 14-step sign walk with four witnessed up-steps such that deleting any adjacent down-up valley leaves exactly two witnessed up-steps. Thus induction cannot always delete a valley while losing at most one witnessed up-step.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def deleteValley14 (u : Fin 15 → ℤ) (j : Fin 13) (i : Fin 13) : ℤ :=
  if i.val ≤ j.val then u ⟨i.val, by omega⟩ else u ⟨i.val + 2, by omega⟩

theorem recaman_valley_deletion_loses_two_witnesses :
    ∃ u : Fin 15 → ℤ, u 0 = 0 ∧ finite_walk 14 u ∧
      (finite_walk_witnessed_up_steps u).card = 4 ∧
      ∀ j : Fin 13, u ⟨j.val + 1, by omega⟩ = u ⟨j.val, by omega⟩ - 1 →
        u ⟨j.val + 2, by omega⟩ = u ⟨j.val, by omega⟩ →
        (finite_walk_witnessed_up_steps (deleteValley14 u j)).card = 2 := by
  let u : Fin 15 → ℤ := ![0,-1,-2,-1,0,1,0,-1,0,1,2,1,2,3,4]
  refine ⟨u, by decide, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · have h : finite_walk_witnessed_up_steps u = {4,9,11,13} := by
      ext t
      simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases t <;> simp [finite_walk_witness, u] <;> decide
    rw [h]; decide
  · intro j h1 h2
    have hj : j = 1 ∨ j = 6 ∨ j = 10 := by
      fin_cases j <;> simp_all [u]
    rcases hj with rfl | rfl | rfl
    all_goals
      first
      | have h : finite_walk_witnessed_up_steps (deleteValley14 u 1) = {7,11} := by
          ext t
          simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          fin_cases t <;> simp [finite_walk_witness, deleteValley14, u] <;> decide
        rw [h]; decide
      | have h : finite_walk_witnessed_up_steps (deleteValley14 u 6) = {4,11} := by
          ext t
          simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          fin_cases t <;> simp [finite_walk_witness, deleteValley14, u] <;> decide
        rw [h]; decide
      | have h : finite_walk_witnessed_up_steps (deleteValley14 u 10) = {4,9} := by
          ext t
          simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          fin_cases t <;> simp [finite_walk_witness, deleteValley14, u] <;> decide
        rw [h]; decide
