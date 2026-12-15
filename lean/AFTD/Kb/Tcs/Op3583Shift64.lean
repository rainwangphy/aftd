import AFTD.Prelude

/-!
# op3583_shift_6_4

Topic: combinatorics   Node: 46318e906a7c

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The displayed primitive polynomial of degree 4 in the angular variable is nonnegative on [−1,1] in every real dimension d ≥ 2. It occurs after 2 shifts of the degree 6 angular polynomial.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift_6_4 (d u : ℝ) (hd : 2 ≤ d) (hu : |u| ≤ 1) :
    0 ≤ (990 - 432*u + 7200*u^2 + 20736*u^3 + 12960*u^4) + (489 - 108*u + 7104*u^2 + 18288*u^3 + 12384*u^4)*(d-2) + (78 + 48*u + 2382*u^2 + 5772*u^3 + 4690*u^4)*(d-2)^2 + (3 + 12*u + 336*u^2 + 768*u^3 + 881*u^4)*(d-2)^3 + (18*u^2 + 36*u^3 + 82*u^4)*(d-2)^4 + (3*u^4)*(d-2)^5 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hz : 0 ≤ d-2 := by linarith
  have h0 : 0 ≤ 990 - 432*u + 7200*u^2 + 20736*u^3 + 12960*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 990 - 432*u + 7200*u^2 + 20736*u^3 + 12960*u^4 = 13536*((-1/2)-u)^4 + 18432*(u-(-1))*((-1/2)-u)^3 + 65088*(u-(-1))^2*((-1/2)-u)^2 + 66816*(u-(-1))^3*((-1/2)-u) + 19584*(u-(-1))^4 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 990 - 432*u + 7200*u^2 + 20736*u^3 + 12960*u^4 = 19584*(0-u)^4 + 89856*(u-(-1/2))*(0-u)^3 + 134208*(u-(-1/2))^2*(0-u)^2 + 66816*(u-(-1/2))^3*(0-u) + 15840*(u-(-1/2))^4 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 990 - 432*u + 7200*u^2 + 20736*u^3 + 12960*u^4 = 990*(1-u)^4 + 3528*(u-0)*(1-u)^3 + 11844*(u-0)^2*(1-u)^2 + 37800*(u-0)^3*(1-u) + 41454*(u-0)^4 by ring]
      positivity
  have h1 : 0 ≤ 489 - 108*u + 7104*u^2 + 18288*u^3 + 12384*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 489 - 108*u + 7104*u^2 + 18288*u^3 + 12384*u^4 = 28752*((-1/2)-u)^4 + 43104*(u-(-1))*((-1/2)-u)^3 + 62976*(u-(-1))^2*((-1/2)-u)^2 + 49152*(u-(-1))^3*((-1/2)-u) + 12912*(u-(-1))^4 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 489 - 108*u + 7104*u^2 + 18288*u^3 + 12384*u^4 = 12912*(0-u)^4 + 54144*(u-(-1/2))*(0-u)^3 + 77952*(u-(-1/2))^2*(0-u)^2 + 32160*(u-(-1/2))^3*(0-u) + 7824*(u-(-1/2))^4 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 489 - 108*u + 7104*u^2 + 18288*u^3 + 12384*u^4 = 489*(1-u)^4 + 1848*(u-0)*(1-u)^3 + 9714*(u-0)^2*(1-u)^2 + 34128*(u-0)^3*(1-u) + 38157*(u-0)^4 by ring]
      positivity
  have h2 : 0 ≤ 78 + 48*u + 2382*u^2 + 5772*u^3 + 4690*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 78 + 48*u + 2382*u^2 + 5772*u^3 + 4690*u^4 = 21280*((-1/2)-u)^4 + 35840*(u-(-1))*((-1/2)-u)^3 + 32664*(u-(-1))^2*((-1/2)-u)^2 + 16952*(u-(-1))^3*((-1/2)-u) + 3538*(u-(-1))^4 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 78 + 48*u + 2382*u^2 + 5772*u^3 + 4690*u^4 = 3538*(0-u)^4 + 11352*(u-(-1/2))*(0-u)^3 + 15864*(u-(-1/2))^2*(0-u)^2 + 4608*(u-(-1/2))^3*(0-u) + 1248*(u-(-1/2))^4 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 78 + 48*u + 2382*u^2 + 5772*u^3 + 4690*u^4 = 78*(1-u)^4 + 360*(u-0)*(1-u)^3 + 2994*(u-0)^2*(1-u)^2 + 10992*(u-0)^3*(1-u) + 12970*(u-0)^4 by ring]
      positivity
  have h3 : 0 ≤ 3 + 12*u + 336*u^2 + 768*u^3 + 881*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 3 + 12*u + 336*u^2 + 768*u^3 + 881*u^4 = 7040*((-1/2)-u)^4 + 13120*(u-(-1))*((-1/2)-u)^3 + 10392*(u-(-1))^2*((-1/2)-u)^2 + 4072*(u-(-1))^3*((-1/2)-u) + 641*(u-(-1))^4 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 3 + 12*u + 336*u^2 + 768*u^3 + 881*u^4 = 641*(0-u)^4 + 1056*(u-(-1/2))*(0-u)^3 + 1344*(u-(-1/2))^2*(0-u)^2 + 96*(u-(-1/2))^3*(0-u) + 48*(u-(-1/2))^4 by ring]
        positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 3 + 12*u + 336*u^2 + 768*u^3 + 881*u^4 = 3*(1-u)^4 + 24*(u-0)*(1-u)^3 + 390*(u-0)^2*(1-u)^2 + 1488*(u-0)^3*(1-u) + 2000*(u-0)^4 by ring]
      positivity
  have h4 : 0 ≤ 18*u^2 + 36*u^3 + 82*u^4 := by
    rcases le_total u 0 with hL4|hR4
    · have h₁ : 0 ≤ u-(-1) := by linarith
      have h₂ : 0 ≤ 0-u := by linarith
      rw [show 18*u^2 + 36*u^3 + 82*u^4 = u^2*(64*(0-u)^2 + 18*(u-(-1))^2) by ring]
      positivity
    · have h₁ : 0 ≤ u-0 := by linarith
      have h₂ : 0 ≤ 1-u := by linarith
      rw [show 18*u^2 + 36*u^3 + 82*u^4 = u^2*(18*(1-u)^2 + 72*(u-0)*(1-u) + 136*(u-0)^2) by ring]
      positivity
  positivity
