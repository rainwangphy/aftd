import AFTD.Prelude

/-!
# op3583_seventh_unpaired_antipodal_failure

Topic: combinatorics   Node: bd9b522d06d0

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

In dimension eight and degree seven the displayed antipodal one-sided row is not nonnegative for all positive r ≤ s.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_unpaired_antipodal_failure :
    let τ := fun r : ℝ => (r+r⁻¹)/2
    let G₁ := fun x : ℝ => x^6+3*x^4/2+3*x^2/8+1/112
    let G₂ := fun x : ℝ => x^5+5*x^3/6+5*x/56
    let G₃ := fun x : ℝ => x^4+3*x^2/7+3/224
    let G₄ := fun x : ℝ => x^3+3*x/16
    let G₅ := fun x : ℝ => x^2+1/18
    let F := fun r s : ℝ =>
      1+(r/s)^7*(-4*(G₁ (τ r)/G₁ (τ s))+15*(G₂ (τ r)/G₂ (τ s))-
        26*(G₃ (τ r)/G₃ (τ s))+49*(G₄ (τ r)/G₄ (τ s))-
        160/3*(G₅ (τ r)/G₅ (τ s))+55*(τ r/τ s)-110/3)
    ¬ ∀ r s : ℝ, 0 < r → r ≤ s → 0 ≤ F r s := by
  intro τ G₁ G₂ G₃ G₄ G₅ F h
  have hh := h (18/5) 4 (by norm_num) (by norm_num)
  norm_num [F,G₁,G₂,G₃,G₄,G₅,τ] at hh
