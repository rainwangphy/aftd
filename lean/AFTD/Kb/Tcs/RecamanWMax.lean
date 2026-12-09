import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_w_max

Topic: combinatorics   Node: 3fb7940acc1c

Provenance: formalization of a published result. Source: scout/2612-03291-recam-an-s-sequence-at-high-altitude.md

For each natural number N, W_max(N) is the maximum number of witnessed up-steps over all length-N integer unit-step walks starting at zero.
-/

open Classical in
/-- The maximum number of witnessed up-steps over all length-N integer unit-step walks from zero. -/
noncomputable def recaman_w_max (N : ℕ) : ℕ := sSup { (finite_walk_witnessed_up_steps u).card |
  (u : Fin (N + 1) → ℤ) (_ : u 0 = 0) (_ : finite_walk N u) }
