import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShortestBandOneHallProperty
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_shortest_band_one_hall_implies_witness_descent

Topic: combinatorics   Node: 4aab600fe9b9

Provenance: helper lemma.

The shortest-window height-band-one matching condition implies the main witness–descent inequality.
-/

theorem recaman_shortest_band_one_hall_implies_witness_descent
    (h : recaman_shortest_band_one_hall_property)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → ℤ)
    (h0 : u 0 = 0) (hu : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  classical
  have h1 := h N hN u h0 hu (finite_walk_witnessed_up_steps u) subset_rfl
  exact h1.trans (Finset.card_filter_le _ _)
