import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWitnessDescentFourThirds

/-!
# recaman_witness_descent_three_halves

Topic: combinatorics   Node: a827ede6dcfe

Provenance: formalization of a published result. Source: https://github.com/the-omega-institute/trureturing/blob/eb21c79527c9/D5/S3/Combinatorics/Games/ChardineThreeHalves.lean

For every finite integer sign walk, twice the number of witnessed up-steps is at most three times the number of down-steps.
-/

theorem recaman_witness_descent_three_halves
    (N : ℕ) (u : Fin (N+1) → ℤ) (hu : finite_walk N u) :
    2 * (finite_walk_witnessed_up_steps u).card ≤
      3 * (finite_walk_down_steps u).card := by
  have h := recaman_witness_descent_four_thirds N u hu
  omega
