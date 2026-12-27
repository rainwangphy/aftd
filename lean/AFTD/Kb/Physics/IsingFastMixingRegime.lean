import AFTD.Prelude
import AFTD.Kb.Physics.IsingBoundaryEventProb
import AFTD.Kb.Physics.IsingMixingTime
import AFTD.Kb.Physics.IsingExteriorBoundary

/-!
# ising_fast_mixing_regime

Topic: statistical_mechanics   Node: e3355a2de167

Provenance: helper lemma. step towards ising_random_boundary_mixing_sharp_bias_threshold

The fast (polynomial) mixing regime at inverse temperature beta and boundary bias p: there exists an exponent C > 0 such that, with probability tending to 1 under the independent boundary measure of parameter p, the boundary Glauber mixing time on the n x n box is at most n^C.
-/

/-- The polynomial-mixing regime at boundary bias p, the first alternative of the sharp-threshold target, packaged as a predicate on (beta, p). -/
noncomputable def ising_fast_mixing_regime (β : ℝ) (p : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ => ising_boundary_event_prob n p
      (fun τ => ising_mixing_time β τ ≤ (n : ℝ) ^ C)) Filter.atTop (nhds 1)
