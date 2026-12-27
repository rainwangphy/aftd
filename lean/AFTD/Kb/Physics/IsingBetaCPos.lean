import AFTD.Prelude
import AFTD.Kb.Physics.IsingBetaC

/-!
# ising_beta_c_pos

Topic: statistical_mechanics   Node: 1a2a33d14440

Provenance: helper lemma. Onsager (1944)

The critical inverse temperature constant ising_beta_c = (1 / 2) * Real.log (1 + Real.sqrt 2) is strictly positive.
-/

/-- The critical inverse temperature of the 2D Ising model on Z^2 is strictly positive. -/
theorem ising_beta_c_pos : 0 < ising_beta_c := by
  unfold ising_beta_c
  apply mul_pos (by norm_num)
  apply Real.log_pos
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith
