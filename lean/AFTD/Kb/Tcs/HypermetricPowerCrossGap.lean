import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricPowerGap

/-!
# hypermetric_power_cross_gap

Topic: combinatorics   Node: 439dc2b84906

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For p,u>0 with u≤1/64, pu≤1 and a,b,c,d of absolute value at most 2 with |a−d|,|b−c|≥1, take r=1 or 2. The ratio (1−uac)(1−ubd)/(r(1−uab)(1−ucd)) raised to p exceeds or equals one plus p times its expanded logarithm plus (pu)²/256.
-/

theorem hypermetric_power_cross_gap (p u a b c d : ℝ) (hp : 0 < p) (hu : 0 < u)
    (hsmall : u ≤ 1/64) (hpu : p*u ≤ 1)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2)
    (had : 1 ≤ |a - d|) (hbc : 1 ≤ |b - c|) (r : ℝ) (hr : r = 1 ∨ r = 2) :
    1 + p * (Real.log (1-u*(a*c)) + Real.log ((1-u*(b*d))/r) -
      Real.log (1-u*(a*b)) - Real.log (1-u*(c*d))) + (p*u)^2/256 ≤
      ((1-u*(a*c)) * ((1-u*(b*d))/r) / ((1-u*(a*b))*(1-u*(c*d)))) ^ p := by
  have bd (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
      15/16 ≤ 1-u*(x*y) ∧ 1-u*(x*y) ≤ 17/16 := by
    have h : |u*(x*y)| ≤ 1/16 := by
      rw [abs_mul, abs_of_pos hu, abs_mul]
      exact (mul_le_mul hsmall (mul_le_mul hx hy (abs_nonneg _) (by norm_num))
        (by positivity) (by norm_num)).trans (by norm_num)
    constructor <;> linarith [abs_le.mp h]
  have prod (x y : ℝ) (hx : 15/16 ≤ x ∧ x ≤ 17/16)
      (hy : 15/16 ≤ y ∧ y ≤ 17/16) : 7/8 ≤ x*y ∧ x*y ≤ 9/8 + 1/64 := by
    constructor
    · exact le_trans (by norm_num)
        (mul_le_mul hx.1 hy.1 (by norm_num) (by linarith [hx.1]))
    · exact (mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by norm_num)).trans (by norm_num)
  let n := (1-u*(a*c))*(1-u*(b*d))
  let z := (1-u*(a*b))*(1-u*(c*d))
  have hn : 7/8 ≤ n ∧ n ≤ 9/8+1/64 := prod _ _ (bd a c ha hc) (bd b d hb hd)
  have hz : 7/8 ≤ z ∧ z ≤ 9/8+1/64 := prod _ _ (bd a b ha hb) (bd c d hc hd)
  have zn : 0 < z := by linarith [hz.1]
  have nn : 0 < n := by linarith [hn.1]
  have rp : 0 < r := by rcases hr with h|h <;> linarith
  have ac : 0 < 1-u*(a*c) := by linarith [(bd a c ha hc).1]
  have bd' : 0 < 1-u*(b*d) := by linarith [(bd b d hb hd).1]
  have ab : 0 < 1-u*(a*b) := by linarith [(bd a b ha hb).1]
  have cd : 0 < 1-u*(c*d) := by linarith [(bd c d hc hd).1]
  rw [← Real.log_mul ac.ne' (div_pos bd' rp).ne',sub_sub,← Real.log_mul ab.ne' cd.ne',
    ← Real.log_div (mul_pos ac (div_pos bd' rp)).ne' zn.ne',← mul_div_assoc]
  change 1 + p * Real.log (n/r/z) + _ ≤ (n/r/z)^p
  apply hypermetric_power_gap p u _ hp hu hpu (div_pos (div_pos nn rp) zn)
  · rw [div_le_iff₀ zn, div_le_iff₀ rp]
    rcases hr with h|h <;> rw [h] <;> linarith [hn.2,hz.1]
  · rw [div_sub_one zn.ne',abs_div,abs_of_pos zn,le_div_iff₀ zn]
    rcases hr with h|h
    · rw [h,div_one]
      have gap : n - z = u * ((a-d)*(b-c)) := by unfold n z; ring
      rw [gap,abs_mul,abs_of_pos hu,abs_mul]
      have lo : (1:ℝ) ≤ |a-d| * |b-c| :=
        by simpa using mul_le_mul had hbc (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg _)
      nlinarith [hz.2]
    · rw [h]
      exact le_trans (by nlinarith [hn.2,hz.1,hz.2] : u/2*z ≤ -(n/2-z))
        (neg_le_abs _)
