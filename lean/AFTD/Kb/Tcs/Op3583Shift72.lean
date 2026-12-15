import AFTD.Prelude

/-!
# op3583_shift_7_2

Topic: combinatorics   Node: 2892f7131a65

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 2 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 5 shifts of the degree 7 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_7_2 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (6 + 14*u + 9*u^2) + (u^2)*(d-2) := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 6 + 14*u + 9*u^2 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 6 + 14*u + 9*u^2 = 4*((-1/2)-u)^2 + 5*(u-(-1))^2 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 6 + 14*u + 9*u^2 = 5*(0-u)^2 + 20*(u-(-1/2))*(0-u) + 24*(u-(-1/2))^2 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 6 + 14*u + 9*u^2 = 6*(1-u)^2 + 26*(u-0)*(1-u) + 29*(u-0)^2 by ring]
      positivity
  positivity
