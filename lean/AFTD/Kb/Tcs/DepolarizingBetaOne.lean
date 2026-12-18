import AFTD.Prelude
import AFTD.Kb.Tcs.DepolarizingBeta
import AFTD.Kb.Tcs.PowerDivergenceQuarterRootBounds

/-!
# depolarizing_beta_one

Topic: information   Node: 214a11bdf634

Provenance: helper lemma. arXiv:2612.27233, Section III

The depolarizing walk base rate beta evaluated at lambda = 1 is 0.
-/

/-- At lambda = 1 (zero noise), the depolarizing walk base rate beta vanishes. -/
theorem depolarizing_beta_one : depolarizing_beta 1 = 0 := by first | exact power_divergence_quarter_root_bounds | (apply power_divergence_quarter_root_bounds <;> assumption) | (apply power_divergence_quarter_root_bounds <;> simp_all) | simpa using power_divergence_quarter_root_bounds | (simp only [depolarizing_beta] at *; first | exact power_divergence_quarter_root_bounds | (apply power_divergence_quarter_root_bounds <;> assumption) | (apply power_divergence_quarter_root_bounds <;> simp_all) | simpa using power_divergence_quarter_root_bounds)
