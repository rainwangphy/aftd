import AFTD.Prelude

/-!
# op3583_dim24_shift6

Topic: combinatorics   Node: 0684653d52bb

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 5 polynomial obtained after 6 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift6 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 26985 + 65088*u + 1096620*u^2 + 2864624*u^3 + 7034440*u^4 + 2950528*u^5 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 26985 + 65088*u + 1096620*u^2 + 2864624*u^3 + 7034440*u^4 + 2950528*u^5 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 26985 + 65088*u + 1096620*u^2 + 2864624*u^3 + 7034440*u^4 + 2950528*u^5 = 2277805*(0-u)^5 + 4469625*(u-(-1))*(0-u)^4 + 304558*(u-(-1))^2*(0-u)^3 + 1106118*(u-(-1))^3*(0-u)^2 + 69837*(u-(-1))^4*(0-u) + 26985*(u-(-1))^5 by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 26985 + 65088*u + 1096620*u^2 + 2864624*u^3 + 7034440*u^4 + 2950528*u^5 = 26985*(1-u)^5 + 200013*(u-0)*(1-u)^4 + 1626822*(u-0)^2*(1-u)^3 + 6814862*(u-0)^3*(1-u)^2 + 16448825*(u-0)^4*(1-u) + 14038285*(u-0)^5 by ring]
      positivity
  exact hv
