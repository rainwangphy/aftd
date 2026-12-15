import AFTD.Prelude

/-!
# op3583_shift_7_5

Topic: combinatorics   Node: 4969a40eabd6

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 5 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 2 shifts of the degree 7 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_7_5 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (99 - 45*u - 360*u^2 + 540*u^3 + 1980*u^4 + 1188*u^5) + (9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5)*(d-2) + (6*u^2 + 58*u^3 + 183*u^4 + 103*u^5)*(d-2)^2 + (9*u^4 + 5*u^5)*(d-2)^3 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 99 - 45*u - 360*u^2 + 540*u^3 + 1980*u^4 + 1188*u^5 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 99 - 45*u - 360*u^2 + 540*u^3 + 1980*u^4 + 1188*u^5 = 1152*((-1/2)-u)^5 + 10800*(u-(-1))*((-1/2)-u)^4 + 15840*(u-(-1))^2*((-1/2)-u)^3 + 12240*(u-(-1))^3*((-1/2)-u)^2 + 6480*(u-(-1))^4*((-1/2)-u) + 1620*(u-(-1))^5 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 99 - 45*u - 360*u^2 + 540*u^3 + 1980*u^4 + 1188*u^5 = 1620*(0-u)^5 + 9720*(u-(-1/2))*(0-u)^4 + 25200*(u-(-1/2))^2*(0-u)^3 + 31680*(u-(-1/2))^3*(0-u)^2 + 16560*(u-(-1/2))^4*(0-u) + 3168*(u-(-1/2))^5 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 99 - 45*u - 360*u^2 + 540*u^3 + 1980*u^4 + 1188*u^5 = 99*(1-u)^5 + 450*(u-0)*(1-u)^4 + 450*(u-0)^2*(1-u)^3 + 180*(u-0)^3*(1-u)^2 + 2295*(u-0)^4*(1-u) + 3402*(u-0)^5 by ring]
      positivity
  have h1 : 0 ≤ 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 = 1920*((-1/2)-u)^5 + 10224*(u-(-1))*((-1/2)-u)^4 + 13728*(u-(-1))^2*((-1/2)-u)^3 + 8424*(u-(-1))^3*((-1/2)-u)^2 + 2808*(u-(-1))^4*((-1/2)-u) + 444*(u-(-1))^5 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 = 444*(0-u)^5 + 1632*(u-(-1/2))*(0-u)^4 + 3720*(u-(-1/2))^2*(0-u)^3 + 4944*(u-(-1/2))^3*(0-u)^2 + 2064*(u-(-1/2))^4*(0-u) + 288*(u-(-1/2))^5 by ring]
        positivity
    · rcases le_total u (1/2) with hL6|hR6
      · rcases le_total u (1/4) with hL8|hR8
        · have h₁ : 0 ≤ u-0 := by linarith
          have h₂ : 0 ≤ (1/4)-u := by linarith
          rw [show 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 = 9216*((1/4)-u)^5 + 36096*(u-0)*((1/4)-u)^4 + 48768*(u-0)^2*((1/4)-u)^3 + 28320*(u-0)^3*((1/4)-u)^2 + 13056*(u-0)^4*((1/4)-u) + 7260*(u-0)^5 by ring]
          positivity
        · have h₁ : 0 ≤ u-(1/4) := by linarith
          have h₂ : 0 ≤ (1/2)-u := by linarith
          rw [show 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 = 7260*((1/2)-u)^5 + 59544*(u-(1/4))*((1/2)-u)^4 + 214272*(u-(1/4))^2*((1/2)-u)^3 + 388608*(u-(1/4))^3*((1/2)-u)^2 + 343872*(u-(1/4))^4*((1/2)-u) + 117888*(u-(1/4))^5 by ring]
          positivity
      · have h₁ : 0 ≤ u-(1/2) := by linarith
        have h₂ : 0 ≤ 1-u := by linarith
        rw [show 9 - 39*u - 54*u^2 + 402*u^3 + 1104*u^4 + 636*u^5 = 3684*(1-u)^5 + 33768*(u-(1/2))*(1-u)^4 + 122232*(u-(1/2))^2*(1-u)^3 + 217728*(u-(1/2))^3*(1-u)^2 + 190800*(u-(1/2))^4*(1-u) + 65856*(u-(1/2))^5 by ring]
        positivity
  have h2 : 0 ≤ 6*u^2 + 58*u^3 + 183*u^4 + 103*u^5 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 6*u^2 + 58*u^3 + 183*u^4 + 103*u^5 = u^2*(224*((-1/2)-u)^3 + 676*(u-(-1))*((-1/2)-u)^2 + 428*(u-(-1))^2*((-1/2)-u) + 79*(u-(-1))^3) by ring]
        positivity
      · rcases le_total u (-1/4) with hL8|hR8
        · have h₁ : 0 ≤ u-(-1/2) := by linarith
          have h₂ : 0 ≤ (-1/4)-u := by linarith
          rw [show 6*u^2 + 58*u^3 + 183*u^4 + 103*u^5 = u^2*(632*((-1/4)-u)^3 + 1132*(u-(-1/2))*((-1/4)-u)^2 + 482*(u-(-1/2))^2*((-1/4)-u) + 85*(u-(-1/2))^3) by ring]
          positivity
        · have h₁ : 0 ≤ u-(-1/4) := by linarith
          have h₂ : 0 ≤ 0-u := by linarith
          rw [show 6*u^2 + 58*u^3 + 183*u^4 + 103*u^5 = u^2*(85*(0-u)^3 + 28*(u-(-1/4))*(0-u)^2 + 224*(u-(-1/4))^2*(0-u) + 384*(u-(-1/4))^3) by ring]
          positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 6*u^2 + 58*u^3 + 183*u^4 + 103*u^5 = u^2*(6*(1-u)^3 + 76*(u-0)*(1-u)^2 + 317*(u-0)^2*(1-u) + 350*(u-0)^3) by ring]
      positivity
  have h3 : 0 ≤ 9*u^4 + 5*u^5 := by
    have h₁ : 0 ≤ u-(-1) := by linarith
    have h₂ : 0 ≤ 1-u := by linarith
    rw [show 9*u^4 + 5*u^5 = u^4*(2*(1-u) + 7*(u-(-1))) by ring]
    positivity
  positivity
