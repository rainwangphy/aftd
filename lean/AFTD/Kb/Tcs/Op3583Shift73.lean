import AFTD.Prelude

/-!
# op3583_shift_7_3

Topic: combinatorics   Node: 4860f54f8162

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 3 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 4 shifts of the degree 7 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_7_3 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (120 + 450*u + 810*u^2 + 450*u^3) + (20 + 78*u + 225*u^2 + 131*u^3)*(d-2) + (15*u^2 + 9*u^3)*(d-2)^2 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 120 + 450*u + 810*u^2 + 450*u^3 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 120 + 450*u + 810*u^2 + 450*u^3 = 240*((-1/2)-u)^3 + 1440*(u-(-1))*((-1/2)-u)^2 + 1080*(u-(-1))^2*((-1/2)-u) + 330*(u-(-1))^3 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 120 + 450*u + 810*u^2 + 450*u^3 = 330*(0-u)^3 + 900*(u-(-1/2))*(0-u)^2 + 1080*(u-(-1/2))^2*(0-u) + 960*(u-(-1/2))^3 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 120 + 450*u + 810*u^2 + 450*u^3 = 120*(1-u)^3 + 810*(u-0)*(1-u)^2 + 2070*(u-0)^2*(1-u) + 1830*(u-0)^3 by ring]
      positivity
  have h1 : 0 ≤ 20 + 78*u + 225*u^2 + 131*u^3 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 20 + 78*u + 225*u^2 + 131*u^3 = 288*((-1/2)-u)^3 + 948*(u-(-1))*((-1/2)-u)^2 + 696*(u-(-1))^2*((-1/2)-u) + 167*(u-(-1))^3 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 20 + 78*u + 225*u^2 + 131*u^3 = 167*(0-u)^3 + 306*(u-(-1/2))*(0-u)^2 + 168*(u-(-1/2))^2*(0-u) + 160*(u-(-1/2))^3 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 20 + 78*u + 225*u^2 + 131*u^3 = 20*(1-u)^3 + 138*(u-0)*(1-u)^2 + 441*(u-0)^2*(1-u) + 454*(u-0)^3 by ring]
      positivity
  have h2 : 0 ≤ 15*u^2 + 9*u^3 := by
    have h₁ : 0 ≤ u-(-1) := by linarith
    have h₂ : 0 ≤ 1-u := by linarith
    rw [show 15*u^2 + 9*u^3 = u^2*(3*(1-u) + 12*(u-(-1))) by ring]
    positivity
  positivity
