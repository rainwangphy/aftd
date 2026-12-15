import AFTD.Prelude

/-!
# op3583_dim24_shift2

Topic: combinatorics   Node: caf4ae4b3dcc

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 9 polynomial obtained after 2 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift2 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 = 190771200*((-1/2)-u)^9 + 1025498880*(u-(-1))*((-1/2)-u)^8 + 2310405120*(u-(-1))^2*((-1/2)-u)^7 + 2922631168*(u-(-1))^3*((-1/2)-u)^6 + 2315911680*(u-(-1))^4*((-1/2)-u)^5 + 1202070528*(u-(-1))^5*((-1/2)-u)^4 + 411222528*(u-(-1))^6*((-1/2)-u)^3 + 89869824*(u-(-1))^7*((-1/2)-u)^2 + 11446272*(u-(-1))^8*((-1/2)-u) + 652032*(u-(-1))^9 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 = 652032*(0-u)^9 + 290304*(u-(-1/2))*(0-u)^8 + 622080*(u-(-1/2))^2*(0-u)^7 + 3138048*(u-(-1/2))^3*(0-u)^6 + 3032064*(u-(-1/2))^4*(0-u)^5 + 4161024*(u-(-1/2))^5*(0-u)^4 + 3260416*(u-(-1/2))^6*(0-u)^3 + 1102848*(u-(-1/2))^7*(0-u)^2 + 175872*(u-(-1/2))^8*(0-u) + 15872*(u-(-1/2))^9 by ring]
        positivity
    · rcases le_total u (1/2) with hL6|hR6
      · rcases le_total u (1/4) with hL8|hR8
        · have h₁ : 0 ≤ u-0 := by linarith
          have h₂ : 0 ≤ (1/4)-u := by linarith
          rw [show 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 = 8126464*((1/4)-u)^9 + 64684032*(u-0)*((1/4)-u)^8 + 259129344*(u-0)^2*((1/4)-u)^7 + 740950016*(u-0)^3*((1/4)-u)^6 + 1599455232*(u-0)^4*((1/4)-u)^5 + 2403090432*(u-0)^5*((1/4)-u)^4 + 2286931968*(u-0)^6*((1/4)-u)^3 + 1254113280*(u-0)^7*((1/4)-u)^2 + 346705920*(u-0)^8*((1/4)-u) + 38476800*(u-0)^9 by ring]
          positivity
        · have h₁ : 0 ≤ u-(1/4) := by linarith
          have h₂ : 0 ≤ (1/2)-u := by linarith
          rw [show 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 = 38476800*((1/2)-u)^9 + 345876480*(u-(1/4))*((1/2)-u)^8 + 1247477760*(u-(1/4))^2*((1/2)-u)^7 + 2296000512*(u-(1/4))^3*((1/2)-u)^6 + 2550398976*(u-(1/4))^4*((1/2)-u)^5 + 3195076608*(u-(1/4))^5*((1/2)-u)^4 + 6017515520*(u-(1/4))^6*((1/2)-u)^3 + 7951417344*(u-(1/4))^7*((1/2)-u)^2 + 5359730688*(u-(1/4))^8*((1/2)-u) + 1426194432*(u-(1/4))^9 by ring]
          positivity
      · have h₁ : 0 ≤ u-(1/2) := by linarith
        have h₂ : 0 ≤ 1-u := by linarith
        rw [show 31 - 129*u + 2088*u^2 + 13568*u^3 - 2832*u^4 - 177792*u^5 - 313024*u^6 + 527616*u^7 + 2015232*u^8 + 965632*u^9 = 2785536*(1-u)^9 + 54273024*(u-(1/2))*(1-u)^8 + 462159360*(u-(1/2))^2*(1-u)^7 + 2252116480*(u-(1/2))^3*(1-u)^6 + 6921455616*(u-(1/2))^4*(1-u)^5 + 13926799872*(u-(1/2))^5*(1-u)^4 + 18370934784*(u-(1/2))^6*(1-u)^3 + 15339912192*(u-(1/2))^7*(1-u)^2 + 7366360320*(u-(1/2))^8*(1-u) + 1551559680*(u-(1/2))^9 by ring]
        positivity
  exact hv
