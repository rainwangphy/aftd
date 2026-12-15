import AFTD.Prelude

/-!
# op3583_dim24_shift8

Topic: combinatorics   Node: 1d590d1b7b39

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 3 polynomial obtained after 8 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift8 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 192 + 669*u + 2520*u^2 + 1330*u^3 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 192 + 669*u + 2520*u^2 + 1330*u^3 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 192 + 669*u + 2520*u^2 + 1330*u^3 = 5704*((-1/2)-u)^3 + 15588*(u-(-1))*((-1/2)-u)^2 + 11124*(u-(-1))^2*((-1/2)-u) + 2570*(u-(-1))^3 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 192 + 669*u + 2520*u^2 + 1330*u^3 = 2570*(0-u)^3 + 4296*(u-(-1/2))*(0-u)^2 + 1932*(u-(-1/2))^2*(0-u) + 1536*(u-(-1/2))^3 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 192 + 669*u + 2520*u^2 + 1330*u^3 = 192*(1-u)^3 + 1245*(u-0)*(1-u)^2 + 4434*(u-0)^2*(1-u) + 4711*(u-0)^3 by ring]
      positivity
  exact hv
