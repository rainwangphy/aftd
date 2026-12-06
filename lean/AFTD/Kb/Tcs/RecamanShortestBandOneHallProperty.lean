import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_shortest_band_one_hall_property

Topic: combinatorics   Node: 088e3e324851

Provenance: helper lemma.

For every finite sign walk from zero and every set S of witnessed up-steps, at least |S| down-steps occur inside the respective shortest witness windows at departure heights within one unit of the witnessed up-step. The condition that every witness start precedes the down-step expresses membership in the shortest witness window.
-/

noncomputable def recaman_shortest_band_one_hall_property : Prop := by
  classical
  exact (∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → ℤ),
    u 0 = 0 → finite_walk N u →
    ∀ S : Finset (Fin N), S ⊆ finite_walk_witnessed_up_steps u →
      S.card ≤ ((finite_walk_down_steps u).filter fun j =>
        ∃ t ∈ S, j < t ∧ |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
          ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ j.castSucc).card)
