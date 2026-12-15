import AFTD.Prelude

/-!
# op3583_shift_6_2

Topic: combinatorics   Node: 4ada94fd3a41

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 2 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 4 shifts of the degree 6 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_6_2 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (25 + 60*u + 40*u^2) + (4 + 10*u + 12*u^2)*(d-2) + (u^2)*(d-2)^2 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 25 + 60*u + 40*u^2 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 25 + 60*u + 40*u^2 = 20*((-1/2)-u)^2 + 20*(u-(-1))^2 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 25 + 60*u + 40*u^2 = 20*(0-u)^2 + 80*(u-(-1/2))*(0-u) + 100*(u-(-1/2))^2 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 25 + 60*u + 40*u^2 = 25*(1-u)^2 + 110*(u-0)*(1-u) + 125*(u-0)^2 by ring]
      positivity
  have h1 : 0 ≤ 4 + 10*u + 12*u^2 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 4 + 10*u + 12*u^2 = 24*((-1/2)-u)^2 + 20*(u-(-1))*((-1/2)-u) + 8*(u-(-1))^2 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 4 + 10*u + 12*u^2 = 8*(0-u)^2 + 12*(u-(-1/2))*(0-u) + 16*(u-(-1/2))^2 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 4 + 10*u + 12*u^2 = 4*(1-u)^2 + 18*(u-0)*(1-u) + 26*(u-0)^2 by ring]
      positivity
  positivity
