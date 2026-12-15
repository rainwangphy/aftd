import AFTD.Prelude

/-!
# op3583_shift_6_3

Topic: combinatorics   Node: f0401f3b5c21

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 3 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 3 shifts of the degree 6 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_6_3 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (30 + 117*u + 240*u^2 + 144*u^3) + (4 + 21*u + 72*u^2 + 43*u^3)*(d-2) + (6*u^2 + 3*u^3)*(d-2)^2 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 30 + 117*u + 240*u^2 + 144*u^3 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 30 + 117*u + 240*u^2 + 144*u^3 = 72*((-1/2)-u)^3 + 492*(u-(-1))*((-1/2)-u)^2 + 384*(u-(-1))^2*((-1/2)-u) + 108*(u-(-1))^3 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 30 + 117*u + 240*u^2 + 144*u^3 = 108*(0-u)^3 + 264*(u-(-1/2))*(0-u)^2 + 252*(u-(-1/2))^2*(0-u) + 240*(u-(-1/2))^3 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 30 + 117*u + 240*u^2 + 144*u^3 = 30*(1-u)^3 + 207*(u-0)*(1-u)^2 + 564*(u-0)^2*(1-u) + 531*(u-0)^3 by ring]
      positivity
  have h1 : 0 ≤ 4 + 21*u + 72*u^2 + 43*u^3 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 4 + 21*u + 72*u^2 + 43*u^3 = 96*((-1/2)-u)^3 + 312*(u-(-1))*((-1/2)-u)^2 + 222*(u-(-1))^2*((-1/2)-u) + 49*(u-(-1))^3 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 4 + 21*u + 72*u^2 + 43*u^3 = 49*(0-u)^3 + 72*(u-(-1/2))*(0-u)^2 + 12*(u-(-1/2))^2*(0-u) + 32*(u-(-1/2))^3 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 4 + 21*u + 72*u^2 + 43*u^3 = 4*(1-u)^3 + 33*(u-0)*(1-u)^2 + 126*(u-0)^2*(1-u) + 140*(u-0)^3 by ring]
      positivity
  have h2 : 0 ≤ 6*u^2 + 3*u^3 := by
    have h₁ : 0 ≤ u-(-1) := by linarith
    have h₂ : 0 ≤ 1-u := by linarith
    rw [show 6*u^2 + 3*u^3 = u^2*((3/2)*(1-u) + (9/2)*(u-(-1))) by ring]
    positivity
  positivity
