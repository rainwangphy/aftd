import AFTD.Prelude

/-!
# op3583_quartic_row_positive

Topic: combinatorics   Node: af10d8621b61

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

For real d ≥ 2, w between zero and one, and 0 ≤ X ≤ z ≤ 1, the displayed quartic F is nonnegative at every real y, and a zero requires X = 1.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_row_positive (d w X z y : ℝ) (hd : 2 ≤ d)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 ≤ X) (hX : X ≤ 1)
    (hz : X ≤ z) (hZ : z ≤ 1) :
    let b := 8*(d+2)/(d+2+3*w)
    let e := 4*(d^2+4*d+6)/(d*(d+4+w))
    let T := 2*(d+3)/d
    let F := ((d+2)*y^2+2*z*y-X)^2 + T*(1-X^2) +
      (z^2-X)*(b*z*y+e*(d*y^2-X)-4*y^2)
    0 ≤ F ∧ (F = 0 → X = 1) := by
  intro b e T F
  have hd0 : 0 < d := by linarith
  have hb : 4 ≤ b := by
    dsimp [b]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hb' : b ≤ 8 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have he : 2*d+4 ≤ d*e := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    apply le_trans (b := (2*d+4)*(d*(d+4+1)))
    · gcongr
    linarith only [hd0, sq_nonneg d, mul_nonneg hd0.le (sq_nonneg d)]
  have he' : d*e ≤ 4*d+4 := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    apply le_trans (b := (4*d+4)*(d*(d+4+0)))
    · linarith only [mul_nonneg hd0.le (sub_nonneg.mpr hd)]
    gcongr
  have he3 : 3 ≤ e := by
    dsimp [e]
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hd, mul_le_mul_of_nonneg_left hw' hd0.le, sq_nonneg (d-2)]
  have hT : T*d = 2*(d+3) := div_mul_cancel₀ _ hd0.ne'
  have hT2 : 2 ≤ T := by apply le_of_mul_le_mul_right _ hd0; linarith
  have hz0 : 0 ≤ z := hx.trans hz
  suffices hf : X < 1 → 0 < F by
    rcases hX.eq_or_lt with h|h
    · have : z = 1 := by linarith
      simp [F,h,this,sq_nonneg]
    · exact ⟨(hf h).le, fun H => False.elim ((hf h).ne' H)⟩
  intro h
  have ht : 0 < 1-X := by linarith
  by_cases hs : X ≤ z^2
  · have hbz : b*z ≤ 8 := by nlinarith only [hb',hZ,hz0]
    have hy : -8*|y| ≤ b*z*y := by
      linarith only [mul_le_mul_of_nonneg_left (neg_le_abs y) (mul_nonneg (by linarith : 0 ≤ b) hz0),
        mul_le_mul_of_nonneg_right hbz (abs_nonneg y)]
    have hy' : -(8/d) - e*X ≤ b*z*y+e*(d*y^2-X)-4*y^2 := by
      have hh : 0 ≤ 2*d*y^2 - 8*|y| + 8/d := by
        apply nonneg_of_mul_nonneg_left _ hd0
        have q := sq_nonneg (d*|y|-2)
        rw [sub_sq, mul_pow, sq_abs] at q
        rw [add_mul, div_mul_cancel₀ 8 hd0.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg y)]
    have hx' : z^2-X ≤ 1-X := by nlinarith only [hZ,hz0]
    have h1 : 0 < T-8/d := by
      apply pos_of_mul_pos_left _ hd0.le
      rw [sub_mul,div_mul_cancel₀ 8 hd0.ne']
      linarith
    have h2 : 0 ≤ 2*T-8/d-e := by
      apply nonneg_of_mul_nonneg_left _ hd0
      rw [sub_mul,sub_mul,div_mul_cancel₀ 8 hd0.ne']
      linarith
    have he0 : 0 ≤ e := by linarith
    have h3 : 0 < T*(1+X)-8/d-e*X := by
      linarith [mul_pos ht h1, mul_nonneg hx h2]
    dsimp [F]
    linarith only [sq_nonneg ((d+2)*y^2+2*z*y-X),
      mul_pos ht h3, mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ 8/d+e*X)]
  · have hdlt : 0 ≤ X-z^2 := by linarith
    have hdx : X-z^2 ≤ (1-X)*X := by nlinarith only [hx,hz]
    have hdx' : 4*(X-z^2) ≤ 1 := by linarith only [hdx,sq_nonneg (2*X-1)]
    have hz' : (8-b)*z ≤ 4 := by nlinarith only [hb,hZ,hz0]
    have hy' : (d*e-4-4*(d+2))*y^2+(b-8)*z*y+(4-e)*X+4*(X-z^2) ≤ 3 := by
      have q' := sq_nonneg (2*|y|-1)
      rw [sub_sq,mul_pow,sq_abs] at q'
      have hy0 : 0 ≤ (8-b)*z := mul_nonneg (sub_nonneg.mpr hb') hz0
      have hn := mul_le_mul_of_nonneg_left (neg_le_abs y) hy0
      linarith only [sq_nonneg y, q', hn, hX, hdx', mul_le_mul_of_nonneg_right he' (sq_nonneg y), mul_le_mul_of_nonneg_right he3 hx,
        mul_le_mul_of_nonneg_right hz' (abs_nonneg y)]
    have h3 : 0 < T*(1+X)-3*X := by nlinarith only [hT2,hx,hX]
    dsimp [F]
    linarith only [sq_nonneg ((d+2)*y^2+2*z*y-X+2*(z^2-X)),
      hdx, mul_pos ht h3, mul_le_mul_of_nonneg_left hy' hdlt]
