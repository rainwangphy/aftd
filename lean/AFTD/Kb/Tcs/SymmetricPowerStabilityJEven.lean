import AFTD.Prelude
import AFTD.Kb.Tcs.SymmetricPowerStabilityJ

/-!
# symmetric_power_stability_j_even

Topic: information   Node: be057d436af9

Provenance: helper lemma. arXiv:2612.13118 Lemma 6 -- Symmetric Noise Stability on the Hypercube: Order 1/2

The symmetric power stability function J_p(u) is even in u: J_p(-u) = J_p(u) for all real parameters p and u.
-/

/-- The symmetric power stability function J_p(u) is even in u. -/
theorem symmetric_power_stability_j_even (p u : ℝ) :
    symmetric_power_stability_j p (-u) = symmetric_power_stability_j p u := by
  unfold symmetric_power_stability_j
  have h1 : (1 + -u) / 2 = (1 - u) / 2 := by ring
  have h2 : (1 - -u) / 2 = (1 + u) / 2 := by ring
  rw [h1, h2, add_comm]
