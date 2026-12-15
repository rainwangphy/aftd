import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SeventhPosCertificate
import AFTD.Kb.Tcs.Op3583SeventhNegCertificate
import AFTD.Kb.Tcs.Op3583SeventhZeroCertificate

/-!
# op3583_eight_dimensional_seventh_correction

Topic: combinatorics   Node: 130a8299c9d4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

For X > Y ≥ 1 and −1 ≤ u ≤ 1, the degree-seven radial correction in dimension eight stays strictly positive even after replacing the radius ratio by X/Y. The radial polynomials are scaled to have integer coefficients.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_eight_dimensional_seventh_correction (X Y u : ℝ)
    (hY : 1 ≤ Y) (hX : Y < X) (hu : |u| ≤ 1) :
    let G₁ := fun t : ℝ => 112*t^6+168*t^4+42*t^2+1
    let G₂ := fun t : ℝ => 168*t^5+140*t^3+15*t
    let G₃ := fun t : ℝ => 224*t^4+96*t^2+3
    let G₄ := fun t : ℝ => 16*t^3+3*t
    let G₅ := fun t : ℝ => 18*t^2+1
    let B := fun G : ℝ → ℝ => (G X-G Y)^2/(G X*G Y)
    0 < (X^7-Y^7)^2/(X*Y)^7 +
      (4*u*B G₁ +
      15*(8*u^2-1)/7*B G₂ +
      26*u*(10*u^2-3)/7*B G₃ +
      7*(40*u^4-20*u^2+1)/3*B G₄ +
      160*u*(56*u^4-40*u^2+5)/63*B G₅ +
      5*(896*u^6-840*u^4+180*u^2-5)/21*B (fun t => t)) := by
  intro G₁ G₂ G₃ G₄ G₅ B
  let D := (G₁ X*G₁ Y)*(G₂ X*G₂ Y)*(G₃ X*G₃ Y)*(G₄ X*G₄ Y)*(G₅ X*G₅ Y)*(X*Y)
  let L (v : ℝ) := 4*v*B G₁ +
      15*(8*v^2-1)/7*B G₂ +
      26*v*(10*v^2-3)/7*B G₃ +
      7*(40*v^4-20*v^2+1)/3*B G₄ +
      160*v*(56*v^4-40*v^2+5)/63*B G₅ +
      5*(896*v^6-840*v^4+180*v^2-5)/21*B (fun t => t)
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := by linarith
  have hD : 0 < 63 * D := by unfold D G₁ G₂ G₃ G₄ G₅; positivity
  have hdiff : 0 < X-Y := sub_pos.mpr hX
  have hdiff' : 0 ≤ Y-1 := sub_nonneg.mpr hY
  have hbound : (X-Y)^2 ≤ 63 * D * ((X^7-Y^7)^2 + (X*Y)^7*L u) := by
    rcases lt_trichotomy u 0 with h|rfl|h
    · have hv : 0 ≤ 1/(-u)-1 := sub_nonneg.mpr
        ((le_div_iff₀ (by linarith : 0 < -u)).mpr (by linarith [(abs_le.mp hu).1]))
      have hs := op3583_seventh_neg_certificate _ (X-Y) (Y-1) hv hdiff.le hdiff'
      have he : (-1:ℝ) / (1 / -u) = u := by field_simp
      simpa only [sub_add_cancel,
        show Y+(X-Y)=X by ring,he,D,G₁,G₂,G₃,G₄,G₅,L,B,← mul_div_assoc] using hs
    · have hs := op3583_seventh_zero_certificate 0 (X-Y) (Y-1) le_rfl hdiff.le hdiff'
      simpa only [sub_add_cancel,show Y+(X-Y)=X by ring,zero_div,
        D,G₁,G₂,G₃,G₄,G₅,L,B,← mul_div_assoc] using hs
    · have hv : 0 ≤ 1/u-1 := sub_nonneg.mpr
        ((le_div_iff₀ h).mpr (by linarith [(abs_le.mp hu).2]))
      have hs := op3583_seventh_pos_certificate _ (X-Y) (Y-1) hv hdiff.le hdiff'
      have he : (1:ℝ) / (1/u) = u := by field_simp
      simpa only [sub_add_cancel,show Y+(X-Y)=X by ring,he,D,G₁,G₂,G₃,G₄,G₅,L,B,
        ← mul_div_assoc] using hs
  have hw := pos_of_mul_pos_right ((sq_pos_of_pos hdiff).trans_le hbound) hD.le
  change 0 < (X^7-Y^7)^2/(X*Y)^7 + L u
  apply pos_of_mul_pos_left _ (show 0 ≤ (X*Y)^7 by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (L u)]
  exact hw
