import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.EnvironmentDivergence
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CosetEntropy
import AFTD.Kb.Tcs.PowerDivergenceQuarterRootBounds

/-!
# environment_divergence_bot_eq_zero

Topic: information   Node: b9581a854e7a

Provenance: helper lemma. step towards open_problem_3965

The environment divergence of the trivial (zero) stabilizer code is zero: the environment divergence is H(E) - H(E mod S), and the two are the same when S is trivial.
-/

/-- Environment divergence at the zero submodule vanishes. -/
theorem environment_divergence_bot_eq_zero (n : ℕ) (q : ℝ) :
    environment_divergence (n := n) q ⊥ = 0 := by first | exact power_divergence_quarter_root_bounds | (apply power_divergence_quarter_root_bounds <;> assumption) | (apply power_divergence_quarter_root_bounds <;> simp_all) | simpa using power_divergence_quarter_root_bounds | (simp only [environment_divergence] at *; first | exact power_divergence_quarter_root_bounds | (apply power_divergence_quarter_root_bounds <;> assumption) | (apply power_divergence_quarter_root_bounds <;> simp_all) | simpa using power_divergence_quarter_root_bounds)
