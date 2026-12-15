import AFTD.Prelude

/-!
# op3583_dim24_shift5

Topic: combinatorics   Node: 6e6132cf0f8b

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 6 polynomial obtained after 5 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift5 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 515107 - 107136*u + 4818282*u^2 + 41251392*u^3 + 277513320*u^4 + 318657024*u^5 + 243663056*u^6 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 515107 - 107136*u + 4818282*u^2 + 41251392*u^3 + 277513320*u^4 + 318657024*u^5 + 243663056*u^6 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 515107 - 107136*u + 4818282*u^2 + 41251392*u^3 + 277513320*u^4 + 318657024*u^5 + 243663056*u^6 = 10669343040*((-1/2)-u)^6 + 36344505600*(u-(-1))*((-1/2)-u)^5 + 53914696416*(u-(-1))^2*((-1/2)-u)^4 + 43556648320*(u-(-1))^3*((-1/2)-u)^3 + 19943373024*(u-(-1))^4*((-1/2)-u)^2 + 4882474368*(u-(-1))^5*((-1/2)-u) + 499878864*(u-(-1))^6 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 515107 - 107136*u + 4818282*u^2 + 41251392*u^3 + 277513320*u^4 + 318657024*u^5 + 243663056*u^6 = 499878864*(0-u)^6 + 1116072000*(u-(-1/2))*(0-u)^5 + 1111361184*(u-(-1/2))^2*(0-u)^4 + 671979392*(u-(-1/2))^3*(0-u)^3 + 588736992*(u-(-1/2))^4*(0-u)^2 + 201229440*(u-(-1/2))^5*(0-u) + 32966848*(u-(-1/2))^6 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 515107 - 107136*u + 4818282*u^2 + 41251392*u^3 + 277513320*u^4 + 318657024*u^5 + 243663056*u^6 = 515107*(1-u)^6 + 2983506*(u-0)*(1-u)^5 + 12009207*(u-0)^2*(1-u)^4 + 69755300*(u-0)^3*(1-u)^3 + 436832433*(u-0)^4*(1-u)^2 + 1019265930*(u-0)^5*(1-u) + 886311045*(u-0)^6 by ring]
      positivity
  exact hv
