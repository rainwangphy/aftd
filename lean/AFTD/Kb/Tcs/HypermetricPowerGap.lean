import AFTD.Prelude

/-!
# hypermetric_power_gap

Topic: combinatorics   Node: 677b49e75c66

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

If p,u>0, pu≤1 and 0<x≤2 with |x−1|≥u/2 then x^p≥1+p log x+(pu)²/256.
-/

open Real in
theorem hypermetric_power_gap (p u x : ℝ) (hp : 0 < p) (hu : 0 < u)
    (hpu : p*u ≤ 1) (hx : 0 < x) (hx' : x ≤ 2) (hg : u/2 ≤ |x-1|) :
    1 + p * Real.log x + (p*u)^2/256 ≤ x^p := by
  rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  let z := p * Real.log x
  have sep : p*u/4 ≤ z ∨ z ≤ -(p*u/4) := by
    rcases le_abs.mp hg with hi|hi
    · left
      have q := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at q
      have r : u/4 ≤ Real.log x := by
        apply le_of_mul_le_mul_left _ hx
        nlinarith only [mul_le_mul_of_nonneg_left q hx.le,
          mul_inv_cancel₀ hx.ne',mul_le_mul_of_nonneg_right hx' hu.le,hi]
      unfold z
      linarith only [mul_le_mul_of_nonneg_left r hp.le]
    · right
      have r : Real.log x ≤ -u/4 := by linarith [Real.log_le_sub_one_of_pos hx]
      unfold z
      linarith only [mul_le_mul_of_nonneg_left r hp.le]
  have hz := Real.add_one_le_exp (z/2)
  have dist : p*u/16 ≤ |Real.exp (z/2)-1| := by
    rcases sep with h|h
    · exact le_trans (by linarith [mul_pos hp hu] : p*u/16 ≤ Real.exp (z/2)-1)
        (le_abs_self _)
    · have hh := Real.add_one_le_exp (-(z/2))
      rw [Real.exp_neg] at hh
      have r := mul_le_mul_of_nonneg_left hh (Real.exp_pos (z/2)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at r
      have s := mul_le_mul_of_nonneg_left h (Real.exp_pos (z/2)).le
      have lo : p*u/16 ≤ -(Real.exp (z/2)-1) := by
        by_cases e : Real.exp (z/2) ≤ 1/2
        · linarith
        · nlinarith only [r,s,mul_le_mul_of_nonneg_right (not_le.mp e).le (mul_pos hp hu).le]
      exact lo.trans (neg_le_abs _)
  have sqd := pow_le_pow_left₀ (by positivity) dist 2
  rw [sq_abs] at sqd
  have ez : Real.exp z = Real.exp (z/2)^2 := by
    rw [sq,← Real.exp_add, add_halves]
  change 1 + z + _ ≤ Real.exp z
  rw [ez]
  linarith only [sqd,hz]
