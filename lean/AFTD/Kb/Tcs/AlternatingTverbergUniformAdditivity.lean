import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergUniformOfLinear
import AFTD.Kb.Tcs.AlternatingTverbergLinearBound
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_uniform_additivity

Topic: combinatorics   Node: 44d5865b06b9

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Combines a rank join with a finite averaging proof of a linear estimate as in https://itsdavis.com/solved-conjectures/results/interleaving-convex-curves/proof/ Corollary 5.

For every positive ε and all sufficiently large dimensions d, simultaneously for all r ≥ 2 and t ≥ 0 the alternating threshold cₜ(d,r) is at least c₀(d,r)+rt−εrd.
-/

set_option maxHeartbeats 3000000
open Filter Topology

/-- For every positive ε and all sufficiently large dimensions d, simultaneously for all r ≥ 2 and t ≥ 0 the alternating threshold cₜ(d,r) is at least c₀(d,r)+rt−εrd. -/
theorem alternating_tverberg_uniform_additivity :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ r : ℕ, 2 ≤ r → ∀ t : ℕ,
      (alternating_tverberg_number d r 0 : ℝ) + (r:ℝ)*t ≤
        (alternating_tverberg_number d r t : ℝ) + ε*r*d := by
  exact alternating_tverberg_uniform_of_linear alternating_tverberg_linear_bound
