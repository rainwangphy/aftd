import AFTD.Prelude
import AFTD.Kb.Physics.DyckFredkinScalingFunction

/-!
# dyckFredkinScalingFunction_zero

Topic: quantum_mechanics   Node: bed7d9a3d57a

Provenance: helper lemma. arXiv:2609.09545, Eq. (2.6)

For every integer a ≥ 2, the bulk scaling function dyckFredkinScalingFunction a 0 vanishes at zero tilt.
-/

/-- The bulk scaling function vanishes at zero tilt b = 0 for any Rényi parameter a ≥ 2. -/
theorem dyckFredkinScalingFunction_zero (a : ℕ) (ha : 2 ≤ a) :
    dyckFredkinScalingFunction a 0 = 0 := by
  unfold dyckFredkinScalingFunction
  have h2a : 2 * a ≠ 0 := by omega
  have ha1 : (a : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  simp [Real.tanh_zero, Real.cosh_zero, h2a, ha1]
  norm_num
