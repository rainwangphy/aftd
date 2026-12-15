import AFTD.Prelude

/-!
# op3583_dim24_shift4

Topic: combinatorics   Node: 6d7bfe9cee2d

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 7 polynomial obtained after 4 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift4 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 = 1284128640*((-1/2)-u)^7 + 5641407360*(u-(-1))*((-1/2)-u)^6 + 10140075072*(u-(-1))^2*((-1/2)-u)^5 + 9895876160*(u-(-1))^3*((-1/2)-u)^4 + 5738513600*(u-(-1))^4*((-1/2)-u)^3 + 1993166208*(u-(-1))^5*((-1/2)-u)^2 + 385911072*(u-(-1))^6*((-1/2)-u) + 32262336*(u-(-1))^7 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 = 32262336*(0-u)^7 + 65761632*(u-(-1/2))*(0-u)^6 + 72269568*(u-(-1/2))^2*(0-u)^5 + 71938240*(u-(-1/2))^3*(0-u)^4 + 35552320*(u-(-1/2))^4*(0-u)^3 + 25784640*(u-(-1/2))^5*(0-u)^2 + 11083136*(u-(-1/2))^6*(0-u) + 1766528*(u-(-1/2))^7 by ring]
        positivity
    · rcases le_total u (1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-0 := by linarith
        have h₂ : 0 ≤ (1/2)-u := by linarith
        rw [show 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 = 1766528*((1/2)-u)^7 + 13648256*(u-0)*((1/2)-u)^6 + 41175360*(u-0)^2*((1/2)-u)^5 + 51933760*(u-0)^3*((1/2)-u)^4 + 34859200*(u-0)^4*((1/2)-u)^3 + 96029568*(u-0)^5*((1/2)-u)^2 + 228481632*(u-0)^6*((1/2)-u) + 158754816*(u-0)^7 by ring]
        positivity
      · have h₁ : 0 ≤ u-(1/2) := by linarith
        have h₂ : 0 ≤ 1-u := by linarith
        rw [show 13801 + 20040*u - 113034*u^2 - 690480*u^3 + 3467640*u^4 + 14731920*u^5 + 34809008*u^6 + 14083680*u^7 = 158754816*(1-u)^7 + 1994085792*(u-(1/2))*(1-u)^6 + 10689654528*(u-(1/2))^2*(1-u)^5 + 31667887040*(u-(1/2))^3*(1-u)^4 + 55959878720*(u-(1/2))^4*(1-u)^3 + 58963816512*(u-(1/2))^5*(1-u)^2 + 34292707200*(u-(1/2))^6*(1-u) + 8489289600*(u-(1/2))^7 by ring]
        positivity
  exact hv
