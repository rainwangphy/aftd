import AFTD.Prelude
import AFTD.Kb.Physics.IsingBoundaryEventProb
import AFTD.Kb.Physics.IsingMixingTime
import AFTD.Kb.Physics.IsingExteriorBoundary

/-!
# ising_slow_mixing_regime

Topic: statistical_mechanics   Node: 1b1180672008

Provenance: helper lemma. step towards ising_random_boundary_mixing_sharp_bias_threshold

The slow (exponential) mixing regime at inverse temperature beta and boundary bias p: there exists a rate c > 0 such that, with probability tending to 1 under the independent boundary measure of parameter p, the boundary Glauber mixing time on the n x n box is at least exp(c n).
-/

/-- The exponentially-slow mixing regime at boundary bias p, the second alternative of the sharp-threshold target, packaged as a predicate on (beta, p). -/
noncomputable def ising_slow_mixing_regime (β : ℝ) (p : ℝ) : Prop := ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => ising_boundary_event_prob n p
      (fun τ => Real.exp (c * (n : ℝ)) ≤ ising_mixing_time β τ)) Filter.atTop (nhds 1)
