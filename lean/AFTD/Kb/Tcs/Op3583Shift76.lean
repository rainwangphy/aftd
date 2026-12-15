import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583QuadraticNonneg

/-!
# op3583_shift_7_6

Topic: combinatorics   Node: 028311d57515

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 6 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 1 shifts of the degree 7 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_7_6 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (18 + 54*u - 27*u^2 - 360*u^3 - 108*u^4 + 648*u^5 + 468*u^6) + (-27*u^2 - 84*u^3 + 54*u^4 + 288*u^5 + 192*u^6)*(d-2) + (12*u^4 + 30*u^5 + 25*u^6)*(d-2)^2 + (u^6)*(d-2)^3 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have ha : 0 ≤ 12 + 30*u + 25*u^2 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 12 + 30*u + 25*u^2 = 28*((-1/2)-u)^2 + 16*(u-(-1))*((-1/2)-u) + 13*(u-(-1))^2 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 12 + 30*u + 25*u^2 = 13*(0-u)^2 + 36*(u-(-1/2))*(0-u) + 48*(u-(-1/2))^2 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 12 + 30*u + 25*u^2 = 12*(1-u)^2 + 54*(u-0)*(1-u) + 67*(u-0)^2 by ring]
      positivity
  have hδ : 0 ≤ 135 + 216*u + 2844*u^2 + 9504*u^3 + 4752*u^4 - 16704*u^5 - 14256*u^6 + 10368*u^7 + 9936*u^8 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · rcases le_total u (-3/4) with hL8|hR8
        · have h₁ : 0 ≤ u-(-1) := by linarith
          have h₂ : 0 ≤ (-3/4)-u := by linarith
          rw [show 135 + 216*u + 2844*u^2 + 9504*u^3 + 4752*u^4 - 16704*u^5 - 14256*u^6 + 10368*u^7 + 9936*u^8 = 1769472*((-3/4)-u)^8 + 18137088*(u-(-1))^2*((-3/4)-u)^6 + 120913920*(u-(-1))^3*((-3/4)-u)^5 + 261660672*(u-(-1))^4*((-3/4)-u)^4 + 282064896*(u-(-1))^5*((-3/4)-u)^3 + 166830336*(u-(-1))^6*((-3/4)-u)^2 + 52240896*(u-(-1))^7*((-3/4)-u) + 6832080*(u-(-1))^8 by ring]
          positivity
        · have h₁ : 0 ≤ u-(-3/4) := by linarith
          have h₂ : 0 ≤ (-1/2)-u := by linarith
          rw [show 135 + 216*u + 2844*u^2 + 9504*u^3 + 4752*u^4 - 16704*u^5 - 14256*u^6 + 10368*u^7 + 9936*u^8 = 6832080*((-1/2)-u)^8 + 57072384*(u-(-3/4))*((-1/2)-u)^7 + 200650752*(u-(-3/4))^2*((-1/2)-u)^6 + 392435712*(u-(-3/4))^3*((-1/2)-u)^5 + 475310592*(u-(-3/4))^4*((-1/2)-u)^4 + 370814976*(u-(-3/4))^5*((-1/2)-u)^3 + 183803904*(u-(-3/4))^6*((-1/2)-u)^2 + 53084160*(u-(-3/4))^7*((-1/2)-u) + 6819840*(u-(-3/4))^8 by ring]
          positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 135 + 216*u + 2844*u^2 + 9504*u^3 + 4752*u^4 - 16704*u^5 - 14256*u^6 + 10368*u^7 + 9936*u^8 = 26640*(0-u)^8 + 224640*(u-(-1/2))*(0-u)^7 + 876096*(u-(-1/2))^2*(0-u)^6 + 2004480*(u-(-1/2))^3*(0-u)^5 + 2737152*(u-(-1/2))^4*(0-u)^4 + 2142720*(u-(-1/2))^5*(0-u)^3 + 956160*(u-(-1/2))^6*(0-u)^2 + 248832*(u-(-1/2))^7*(0-u) + 34560*(u-(-1/2))^8 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 135 + 216*u + 2844*u^2 + 9504*u^3 + 4752*u^4 - 16704*u^5 - 14256*u^6 + 10368*u^7 + 9936*u^8 = 135*(1-u)^8 + 1296*(u-0)*(1-u)^7 + 8136*(u-0)^2*(1-u)^6 + 38664*(u-0)^3*(1-u)^5 + 111942*(u-0)^4*(1-u)^4 + 169344*(u-0)^5*(1-u)^3 + 110160*(u-0)^6*(1-u)^2 + 17928*(u-0)^7*(1-u) + 6795*(u-0)^8 by ring]
      positivity
  have hap : 0 < 12 + 30*u + 25*u^2 := by nlinarith [sq_nonneg (5*u+3)]
  have hh : 0 ≤ 4*(12 + 30*u + 25*u^2)*(18 + 54*u - 27*u^2 - 360*u^3 - 108*u^4 + 648*u^5 + 468*u^6) - (-27 - 84*u + 54*u^2 + 288*u^3 + 192*u^4)^2 := hδ.trans_eq (by ring)
  have ht := op3583_quadratic_nonneg hap hh ((d-2)*u^2)
  exact (add_nonneg ht (show 0 ≤ u^6*(d-2)^3 by positivity)).trans_eq (by ring)
