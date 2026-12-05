import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# short_star_scalar_lower_bound

Topic: combinatorics   Node: 7f0d40ad6932

Provenance: helper lemma. One-variable short-star capacity estimate for arXiv:2612.00371v1, Conjecture 8.2.

For every positive real z, z squared plus z cubed minus two minus twice log z is at least log(633/1000).
-/

theorem short_star_scalar_lower_bound (z : ℝ) (hz : 0 < z) :
    Real.log ((633:ℝ)/1000) ≤ z^2 + z^3 - 2 - 2*Real.log z := by
  have ha : (7:ℝ)/10 ≠ 0 := by norm_num
  have hb : 10*z/7 ≠ 0 := by positivity
  have he : (7:ℝ)/10 * (10*z/7) = z := by ring
  have ht := Real.log_le_sub_one_of_pos (show 0 < 10*z/7 by positivity)
  have hlog : Real.log z ≤ Real.log ((7:ℝ)/10) + (10*z/7-1) := by
    calc
      Real.log z = Real.log ((7:ℝ)/10 * (10*z/7)) := by rw [he]
      _ = Real.log ((7:ℝ)/10) + Real.log (10*z/7) := Real.log_mul ha hb
      _ ≤ _ := by linarith
  have hcube : 0 ≤ (z-(7:ℝ)/10)^2 * (z+7/5) := by positivity
  have hquad : 0 ≤ (z-(971:ℝ)/1400)^2 := sq_nonneg _
  have hpoly : -(146:ℝ)/125 ≤ z^2 + z^3 - (20:ℝ)/7*z := by nlinarith [hcube,hquad]
  have hnum : Real.log ((633:ℝ)/1000) + 2*Real.log ((7:ℝ)/10) < -(146:ℝ)/125 := by num_ineq
  linarith
