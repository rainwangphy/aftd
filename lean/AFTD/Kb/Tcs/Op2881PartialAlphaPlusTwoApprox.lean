import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBurningAlpha
import AFTD.Kb.Tcs.DeterministicWeightedBurningApproxAlgorithm
import AFTD.Kb.Tcs.Op2881TightApproxDeterministicWeightedBurning
import AFTD.Kb.Tcs.VertexWeightedBurningNumber

/-!
# op_2881_partial_alpha_plus_two_approx

Topic: approximation   Node: 20d1a6a0b6ba

Provenance: formalization of a published result. Source: arXiv:2612.02839 Theorem 4.5

Theorem 4.5 of arXiv:2612.02839: There exists a deterministic polynomial-time approximation algorithm DeterministicWeightedBurningApproxAlgorithm with approximation ratio weighted_burning_alpha + 2.
-/

/-- Theorem 4.5 of arXiv:2612.02839: there exists a deterministic polynomial-time algorithm achieving approximation ratio alpha + 2 for vertex-weighted graph burning. -/
theorem op_2881_partial_alpha_plus_two_approx : Nonempty (DeterministicWeightedBurningApproxAlgorithm (weighted_burning_alpha + 2)) := by
  rcases op_2881_tight_approx_deterministic_weighted_burning with ⟨A⟩
  refine ⟨⟨A.compute_schedule, A.step_bound, A.is_valid, ?_⟩⟩
  intro n G hG hn w
  have h_le := A.approx_ratio n G hG hn w
  have h_nonneg : 0 ≤ (vertex_weighted_burning_number G w : ℝ) := Nat.cast_nonneg _
  have h_c : weighted_burning_alpha ≤ weighted_burning_alpha + 2 := by linarith
  have h_mul := mul_le_mul_of_nonneg_right h_c h_nonneg
  linarith
