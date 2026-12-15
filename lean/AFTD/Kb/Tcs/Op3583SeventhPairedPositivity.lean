import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583EightDimensionalSeventhCorrection

/-!
# op3583_seventh_paired_positivity

Topic: combinatorics   Node: d96388b208af

Provenance: original. Related work: OP-3583, arXiv:2612.17520, equations (5) and (6) and the open sign question after Conjecture 4.2. For d = 8 and p = 7 the expression below equals twice the unequally weighted radial correction (A−1)M, before adding the nonnegative angular polynomial. The factors G are rescaled by positive constants which cancel in ratios.

Let r and s be distinct positive reals and let u be real with |u| ≤ 1. Put X = (r+1/r)/2 and Y = (s+1/s)/2. For a real function G let B(G) = (G(X)−G(Y))²/(G(X)G(Y)). For real t put G1(t)=112t^6+168t^4+42t²+1, G2(t)=168t^5+140t³+15t, G3(t)=224t^4+96t²+3, G4(t)=16t³+3t, G5(t)=18t²+1, G6(t)=t. Then (r^7−s^7)²/(rs)^7 + 4u B(G1) + 15(8u²−1)B(G2)/7 + 26u(10u²−3)B(G3)/7 + 7(40u^4−20u²+1)B(G4)/3 + 160u(56u^4−40u²+5)B(G5)/63 + 5(896u^6−840u^4+180u²−5)B(G6)/21 is strictly positive.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_paired_positivity (r s u : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) (hu : |u| ≤ 1) :
    let X := (r + r⁻¹)/2
    let Y := (s + s⁻¹)/2
    let G₁ := fun t : ℝ => 112*t^6+168*t^4+42*t^2+1
    let G₂ := fun t : ℝ => 168*t^5+140*t^3+15*t
    let G₃ := fun t : ℝ => 224*t^4+96*t^2+3
    let G₄ := fun t : ℝ => 16*t^3+3*t
    let G₅ := fun t : ℝ => 18*t^2+1
    let B := fun G : ℝ → ℝ => (G X-G Y)^2/(G X*G Y)
    0 < (r^7-s^7)^2/(r*s)^7 +
      (4*u*B G₁ +
      15*(8*u^2-1)/7*B G₂ +
      26*u*(10*u^2-3)/7*B G₃ +
      7*(40*u^4-20*u^2+1)/3*B G₄ +
      160*u*(56*u^4-40*u^2+5)/63*B G₅ +
      5*(896*u^6-840*u^4+180*u^2-5)/21*B (fun t => t)) := by
  intro X Y G₁ G₂ G₃ G₄ G₅ B
  have ht (a : ℝ) (ha : 0 < a) : 1 ≤ (a+a⁻¹)/2 := by
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have hX : 1 ≤ X := ht _ hr
  have hY : 1 ≤ Y := ht _ hs
  have hx : 0 < X := by linarith
  have hy : 0 < Y := by linarith
  have hm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      (((a+a⁻¹)/2)*a)^7 ≤ (((b+b⁻¹)/2)*b)^7 ∧
      (((b+b⁻¹)/2)*a)^7 ≤ (((a+a⁻¹)/2)*b)^7 := by
    constructor
    · apply pow_le_pow_left₀ (by positivity)
      field_simp
      nlinarith
    · apply pow_le_pow_left₀ (by positivity)
      field_simp
      nlinarith
  have hprod : 0 ≤ ((X*r)^7-(Y*s)^7)*((Y*r)^7-(X*s)^7) := by
    rcases le_total s r with h|h
    · obtain ⟨h1,h2⟩ := hm s r hs hr h
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    · obtain ⟨h1,h2⟩ := hm r s hr hs h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
  have hb : (X^7-Y^7)^2/(X*Y)^7 ≤ (r^7-s^7)^2/(r*s)^7 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hprod]
  rcases lt_trichotomy Y X with h|h|h
  · exact lt_of_lt_of_le (op3583_eight_dimensional_seventh_correction X Y u hY h hu)
      (add_le_add_left hb _)
  · have hzero (G : ℝ → ℝ) : B G = 0 := by simp [B,h]
    have hne' : r^7 ≠ s^7 := by
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact (pow_lt_pow_left₀ hl hr.le (by decide : 7 ≠ 0)).ne
      exact (pow_lt_pow_left₀ hl hs.le (by decide : 7 ≠ 0)).ne'
    simp only [hzero,mul_zero,add_zero]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne')) (by positivity)
  · have ht' := op3583_eight_dimensional_seventh_correction Y X u hX h hu
    have hflip (G : ℝ → ℝ) : (G Y-G X)^2/(G Y*G X) = B G := by
      rw [sub_sq_comm,mul_comm]
    dsimp only at ht'
    rw [hflip G₁,hflip G₂,hflip G₃,hflip G₄,hflip G₅,hflip (fun a => a),
      sub_sq_comm (Y^7),mul_comm Y X] at ht'
    exact lt_of_lt_of_le ht' (add_le_add_left hb _)
