import AFTD.Prelude

/-!
# op3583_dim24_shift9

Topic: combinatorics   Node: d743f07c0df4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 2 polynomial obtained after 9 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift9 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 10 + 22*u + 35*u^2 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 10 + 22*u + 35*u^2 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 10 + 22*u + 35*u^2 = 92*((-1/2)-u)^2 + 88*(u-(-1))*((-1/2)-u) + 31*(u-(-1))^2 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 10 + 22*u + 35*u^2 = 31*(0-u)^2 + 36*(u-(-1/2))*(0-u) + 40*(u-(-1/2))^2 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 10 + 22*u + 35*u^2 = 10*(1-u)^2 + 42*(u-0)*(1-u) + 67*(u-0)^2 by ring]
      positivity
  exact hv
