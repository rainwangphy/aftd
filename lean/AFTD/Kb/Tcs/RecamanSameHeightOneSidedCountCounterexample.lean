import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_same_height_one_sided_count_counterexample

Topic: combinatorics   Node: 9fca5e047b7c

Provenance: helper lemma.

There is a walk with four witnessed up-steps at the same height and only three down-steps anywhere at that height or the one immediately below it. This refutes the one-sided same-height matching proposal even without window restrictions.
-/

theorem recaman_same_height_one_sided_count_counterexample :
    ∃ (N : ℕ) (u : Fin (N+1) → ℤ) (S : Finset (Fin N)) (q : ℤ),
      u 0 = 0 ∧ finite_walk N u ∧ S ⊆ finite_walk_witnessed_up_steps u ∧
      (∀ t ∈ S, u t.castSucc = q) ∧
      ((finite_walk_down_steps u).filter
        (fun j => q - 1 ≤ u j.castSucc ∧ u j.castSucc ≤ q)).card < S.card := by
  let u : Fin 35 → ℤ := ![0,-1,-2,-3,-2,-1,0,1,2,3,2,1,2,1,0,-1,-2,-3,-4,-3,-2,-1,0,1,2,1,2,1,2,1,2,1,2,1,2]
  refine ⟨34, u, {11,25,31,33}, 1, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro t
    fin_cases t <;> decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 6, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 14, by unfold finite_walk_witness; decide⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  · have hd : (finite_walk_down_steps u).filter
        (fun j => (1 : ℤ) - 1 ≤ u j.castSucc ∧ u j.castSucc ≤ 1) = {0,13,14} := by
      ext j
      simp only [Finset.mem_filter, finite_walk_down_steps, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases j <;> decide
    rw [hd]
    decide
