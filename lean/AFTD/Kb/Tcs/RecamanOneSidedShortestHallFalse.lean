import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_one_sided_shortest_hall_false

Topic: combinatorics   Node: ca607348d254

Provenance: helper lemma.

The shortest-window matching cannot always use only down-steps departing at the witness height or one level below: there is a five-to-four Hall obstruction. The example still has a full band-one matching.
-/

theorem recaman_one_sided_shortest_hall_false :
    ∃ (N : ℕ) (u : Fin (N+1) → ℤ) (S T : Finset (Fin N)),
      u 0 = 0 ∧ finite_walk N u ∧ S ⊆ finite_walk_witnessed_up_steps u ∧
      (∀ j : Fin N, j ∈ T ↔
        j ∈ finite_walk_down_steps u ∧ ∃ i ∈ S, j < i ∧
          (-1 : ℤ) ≤ u j.castSucc - u i.castSucc ∧
          u j.castSucc - u i.castSucc ≤ 0 ∧
          ∀ s : Fin (N+1), finite_walk_witness u s i → s ≤ j.castSucc) ∧
      T.card < S.card := by
  let u : Fin 28 → ℤ := ![0,-1,0,1,2,3,2,1,0,-1,-2,-3,-2,-1,0,1,2,3,2,1,2,3,4,3,2,3,2,3]
  let S : Finset (Fin 27) := {3, 15, 19, 21, 26}
  let T : Finset (Fin 27) := {0, 7, 8, 18}
  refine ⟨27, u, S, T, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · unfold finite_walk
    decide
  · intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 8, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 18, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 7, by unfold finite_walk_witness; decide⟩
  · simp only [finite_walk_down_steps, Finset.mem_filter, Finset.mem_univ, true_and,
      finite_walk_witness, S, T]
    decide
  · decide
