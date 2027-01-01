import AFTD.Prelude

/-!
# odd_prime_log_weight_bound

Topic: graphs   Node: 691281159a08

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Estimates to fit prime groups into input capacities.

For naturals r,n with 2 ≤ r and r² < 2n, the weight r^(log(2)/log(2n) − 1) is at most 1/r + (17/20)(log(r)/r)/log(2n) and also at most 2/r.
-/

theorem odd_prime_log_weight_bound {r n : ℕ} (hr : 2 ≤ r) (hn : r * r < 2 * n) :
    (r : ℝ) ^ (Real.log 2 / Real.log (2 * n) - 1) ≤
        1 / (r : ℝ) + (17 / 20) * (Real.log r / r) / Real.log (2 * n) ∧
    (r : ℝ) ^ (Real.log 2 / Real.log (2 * n) - 1) ≤ 2 / (r : ℝ) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr'
  have hrr : (r : ℝ) * r < 2 * n := by exact_mod_cast hn
  have hlog := Real.log_lt_log (mul_pos hr0 hr0) hrr
  rw [Real.log_mul hr0.ne' hr0.ne'] at hlog
  have hlr := Real.log_pos hr'
  have hln : 0 < Real.log (2 * n) := by linarith only [hlog, hlr]
  let t := Real.log r / Real.log (2 * n)
  have ht : 0 ≤ t := (div_pos hlr hln).le
  have ht' : t ≤ 1 / 2 := by
    apply (div_le_iff₀ hln).mpr
    linarith only [hlog]
  have hhalf : Real.exp (Real.log 2 / 2) ≤ 57 / 40 := by
    rw [Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
    norm_num
  have hb : (r : ℝ) ^ (Real.log 2 / Real.log (2 * n)) ≤ 1 + 17 / 20 * t := by
    rw [Real.rpow_def_of_pos hr0]
    calc
      _ = Real.exp ((1 - 2 * t) * 0 + (2 * t) * (Real.log 2 / 2)) := by
        congr 1
        dsimp [t]
        ring
      _ ≤ (1 - 2 * t) * Real.exp 0 + (2 * t) * Real.exp (Real.log 2 / 2) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
          (by linarith only [ht']) (by linarith only [ht]) (by ring)
      _ ≤ 1 + 17 / 20 * t := by
        rw [Real.exp_zero]
        linarith only [mul_le_mul_of_nonneg_left hhalf ht]
  rw [Real.rpow_sub_one hr0.ne']
  constructor
  · calc
      _ ≤ (1 + 17 / 20 * t) / r := div_le_div_of_nonneg_right hb hr0.le
      _ = _ := by
        dsimp [t]
        ring
  · exact div_le_div_of_nonneg_right (hb.trans (by linarith only [ht'])) hr0.le
