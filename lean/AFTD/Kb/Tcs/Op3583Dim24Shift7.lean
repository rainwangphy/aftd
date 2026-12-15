import AFTD.Prelude

/-!
# op3583_dim24_shift7

Topic: combinatorics   Node: 0b787e3334a3

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 4 polynomial obtained after 7 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift7 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 5379 + 22560*u + 165732*u^2 + 212800*u^3 + 200984*u^4 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 5379 + 22560*u + 165732*u^2 + 212800*u^3 + 200984*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 5379 + 22560*u + 165732*u^2 + 212800*u^3 + 200984*u^4 = 2187760*((-1/2)-u)^4 + 4955520*(u-(-1))*((-1/2)-u)^3 + 4672944*(u-(-1))^2*((-1/2)-u)^2 + 2048096*(u-(-1))^3*((-1/2)-u) + 343896*(u-(-1))^4 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 5379 + 22560*u + 165732*u^2 + 212800*u^3 + 200984*u^4 = 343896*(0-u)^4 + 703072*(u-(-1/2))*(0-u)^3 + 637872*(u-(-1/2))^2*(0-u)^2 + 163776*(u-(-1/2))^3*(0-u) + 86064*(u-(-1/2))^4 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 5379 + 22560*u + 165732*u^2 + 212800*u^3 + 200984*u^4 = 5379*(1-u)^4 + 44076*(u-0)*(1-u)^3 + 265686*(u-0)^2*(1-u)^2 + 633460*(u-0)^3*(1-u) + 607455*(u-0)^4 by ring]
      positivity
  exact hv
