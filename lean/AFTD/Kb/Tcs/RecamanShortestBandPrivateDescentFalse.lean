import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_shortest_band_private_descent_false

Topic: combinatorics   Node: 71eba20c535d

Provenance: helper lemma.

A set of witnessed up-steps can have no private shortest-window band-one descent: each descent eligible for any member is eligible for another member. Nevertheless this example has a full matching, so the private-neighbor induction is too strong.
-/

theorem recaman_shortest_band_private_descent_false :
    ∃ (N : ℕ) (u : Fin (N+1) → ℤ) (S : Finset (Fin N)),
      u 0 = 0 ∧ finite_walk N u ∧ S.Nonempty ∧ S ⊆ finite_walk_witnessed_up_steps u ∧
      ∀ i ∈ S, ∀ j : Fin N,
        (j ∈ finite_walk_down_steps u ∧ j < i ∧
         |u j.castSucc - u i.castSucc| ≤ (1 : ℤ) ∧
         (∀ s : Fin (N+1), finite_walk_witness u s i → s ≤ j.castSucc)) →
        ∃ k ∈ S, k ≠ i ∧ j < k ∧
          |u j.castSucc - u k.castSucc| ≤ (1 : ℤ) ∧
          ∀ s : Fin (N+1), finite_walk_witness u s k → s ≤ j.castSucc := by
  let u : Fin 35 → ℤ :=
    ![0,-1,-2,-1,0,1,0,1,0,1,0,1,2,1,0,1,2,1,0,-1,-2,-3,-2,-1,-2,-1,0,1,0,1,2,1,2,3,4]
  let S : Finset (Fin 34) := {11, 29, 31, 33}
  refine ⟨34, u, S, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · unfold finite_walk
    decide
  · decide
  · intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [finite_walk_witnessed_up_steps, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 6, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 0, by unfold finite_walk_witness; decide⟩
    · exact ⟨by decide, 30, by unfold finite_walk_witness; decide⟩
  · simp only [finite_walk_down_steps, Finset.mem_filter, Finset.mem_univ, true_and,
      finite_walk_witness, S]
    decide
