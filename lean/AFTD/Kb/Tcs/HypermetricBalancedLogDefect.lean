import AFTD.Prelude

/-!
# hypermetric_balanced_log_defect

Topic: combinatorics   Node: 104991f0d5da

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For 0<u≤1/64 and u≤p/10⁶, log((1−4u)(1−u)⁴(1+2u)⁴)−log((1+4u)(1+u)⁴(1−2u)⁴), expanded into six terms, is at least −pu²/1024.
-/

theorem hypermetric_balanced_log_defect (p u : ℝ) (hu : 0 < u)
    (hs : u ≤ 1/64) (hp : u ≤ p/1000000) :
    -(p*u^2/1024) ≤ Real.log (1-4*u) + 4 * Real.log (1-u) + 4 * Real.log (1+2*u)
      - (Real.log (1+4*u) + 4 * Real.log (1+u) + 4 * Real.log (1-2*u)) := by
  let a := (1-4*u)*(1-u)^4*(1+2*u)^4
  let b := (1+4*u)*(1+u)^4*(1-2*u)^4
  have h1 : 0 < 1-4*u := by linarith
  have h2 : 0 < 1-2*u := by linarith
  have h3 : 0 < 1-u := by linarith
  have h4 : 0 < 1+4*u := by positivity
  have h5 : 0 < 1+2*u := by positivity
  have h6 : 0 < 1+u := by positivity
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have h : 1/2 ≤ a := by
    have e : (3/4:ℝ) ≤ (1-u)^4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 63/64)
        (by linarith : 63/64 ≤ 1-u) 4)
    have f := one_le_pow₀ (show 1 ≤ 1+2*u by linarith) (n := 4)
    unfold a
    exact le_trans (by norm_num) (mul_le_mul
      (mul_le_mul (by linarith : 3/4 ≤ 1-4*u) e (by norm_num) h1.le) f
      (by norm_num) (by positivity))
  have gap : b-a ≤ 160*u^3 := by
    have id : b-a = 8*u^3*(16*u^6-9*u^2+3) := by unfold a b; ring
    rw [id]
    have e := pow_le_one₀ hu.le (show u ≤ 1 by linarith) (n := 6)
    have hi : 16*u^6-9*u^2+3 ≤ 20 := by linarith [sq_nonneg u]
    linarith only [mul_le_mul_of_nonneg_left hi (pow_nonneg hu.le 3)]
  have aux : -(p*u^2/1024) ≤ Real.log a - Real.log b := by
    have f := Real.log_le_sub_one_of_pos (div_pos pb pa)
    rw [Real.log_div pb.ne' pa.ne'] at f
    have upper : b/a ≤ 1 + p*u^2/1024 := by
      rw [div_le_iff₀ pa]
      have pp : 0 < p := by linarith
      linarith only [gap,show 0 ≤ p*u^2 by positivity,mul_le_mul_of_nonneg_right hp (sq_nonneg u),
        mul_le_mul_of_nonneg_left h (show 0 ≤ p*u^2 by positivity)]
    linarith
  unfold a b at aux
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' (by positivity),
    Real.log_mul (mul_pos h4 (pow_pos h6 4)).ne' (pow_pos h2 4).ne',
    Real.log_mul h4.ne' (pow_pos h6 4).ne'] at aux
  simpa only [Real.log_pow,Nat.cast_ofNat] using aux
