import AFTD.Prelude

/-!
# op3583_shift_7_4

Topic: combinatorics   Node: 5030c2184a4b

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 4 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 3 shifts of the degree 7 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_7_4 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (585 + 720*u + 5400*u^2 + 10800*u^3 + 5940*u^4) + (204 + 432*u + 3678*u^2 + 6744*u^3 + 3972*u^4)*(d-2) + (19 + 64*u + 720*u^2 + 1264*u^3 + 917*u^4)*(d-2)^2 + (42*u^2 + 72*u^3 + 88*u^4)*(d-2)^3 + (3*u^4)*(d-2)^4 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 585 + 720*u + 5400*u^2 + 10800*u^3 + 5940*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 585 + 720*u + 5400*u^2 + 10800*u^3 + 5940*u^4 = 405*(0-u)^4 + 180*(u-(-1))*(0-u)^3 + 6750*(u-(-1))^2*(0-u)^2 + 1620*(u-(-1))^3*(0-u) + 585*(u-(-1))^4 by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 585 + 720*u + 5400*u^2 + 10800*u^3 + 5940*u^4 = 585*(1-u)^4 + 3060*(u-0)*(1-u)^3 + 11070*(u-0)^2*(1-u)^2 + 26100*(u-0)^3*(1-u) + 23445*(u-0)^4 by ring]
      positivity
  have h1 : 0 ≤ 204 + 432*u + 3678*u^2 + 6744*u^3 + 3972*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 204 + 432*u + 3678*u^2 + 6744*u^3 + 3972*u^4 = 678*(0-u)^4 + 132*(u-(-1))*(0-u)^3 + 3606*(u-(-1))^2*(0-u)^2 + 384*(u-(-1))^3*(0-u) + 204*(u-(-1))^4 by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 204 + 432*u + 3678*u^2 + 6744*u^3 + 3972*u^4 = 204*(1-u)^4 + 1248*(u-0)*(1-u)^3 + 6198*(u-0)^2*(1-u)^2 + 16212*(u-0)^3*(1-u) + 15030*(u-0)^4 by ring]
      positivity
  have h2 : 0 ≤ 19 + 64*u + 720*u^2 + 1264*u^3 + 917*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 19 + 64*u + 720*u^2 + 1264*u^3 + 917*u^4 = 328*(0-u)^4 + 60*(u-(-1))*(0-u)^3 + 642*(u-(-1))^2*(0-u)^2 + 12*(u-(-1))^3*(0-u) + 19*(u-(-1))^4 by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 19 + 64*u + 720*u^2 + 1264*u^3 + 917*u^4 = 19*(1-u)^4 + 140*(u-0)*(1-u)^3 + 1026*(u-0)^2*(1-u)^2 + 2972*(u-0)^3*(1-u) + 2984*(u-0)^4 by ring]
      positivity
  have h3 : 0 ≤ 42*u^2 + 72*u^3 + 88*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 42*u^2 + 72*u^3 + 88*u^4 = u^2*(58*(0-u)^2 + 12*(u-(-1))*(0-u) + 42*(u-(-1))^2) by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 42*u^2 + 72*u^3 + 88*u^4 = u^2*(42*(1-u)^2 + 156*(u-0)*(1-u) + 202*(u-0)^2) by ring]
      positivity
  positivity
