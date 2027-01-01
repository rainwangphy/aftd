import AFTD.Prelude

/-!
# odd_prime_sieve_log_rounding

Topic: graphs   Node: 8ebec1519529

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For all sufficiently large n put L = log(2n). Then n ≥ 2 and every integer d ≥ 2 satisfies min(d,n)L ≤ 1.1n log d. If d² < 2n then dL ≤ 0.02n log d.
-/

open Filter Topology in
theorem odd_prime_sieve_log_rounding :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n ∧ ∀ d : ℕ, 2 ≤ d →
      let L := Real.log (2*(n:ℝ))
      (min (d:ℝ) n * L ≤ (11/10:ℝ)*n*Real.log d) ∧
        (d*d < 2*n → (d:ℝ)*L ≤ (1/50:ℝ)*n*Real.log d) := by
  have big : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ratio : Tendsto (fun x : ℝ => (Real.log x)^2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp big).eventually (eventually_ge_atTop (40:ℝ)),
    (ratio.comp big).eventually (gt_mem_nhds (show 0 < (Real.log 2 / 100)^2 by positivity))]
    with n hn hl hs
  refine ⟨hn, ?_⟩
  intro d hd L
  change 40 ≤ L at hl
  change L^2 / (2*(n:ℝ)) < (Real.log 2 / 100)^2 at hs
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by linarith only [n2]
  have dp : (0:ℝ) < d := by linarith only [d2]
  have lp : 0 ≤ L := by linarith only [hl]
  have large : (0:ℝ) < 2*n := by positivity
  have ld := Real.log_le_log (by norm_num : (0:ℝ)<2) d2
  have pos := lg.trans_le ld
  have small (h : d*d < 2*n) : (d:ℝ)*L ≤ (1/50:ℝ)*n*Real.log d := by
    have sqd : (d:ℝ)^2 ≤ 2*n := by
      rw [sq]
      exact_mod_cast h.le
    have sqL := ((div_lt_iff₀ large).mp hs).le
    calc
      _ ≤ (1/50:ℝ)*n*Real.log 2 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow]
        exact (mul_le_mul sqd sqL (sq_nonneg L) large.le).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left ld (by positivity)
  refine ⟨?_, small⟩
  by_cases h : d*d < 2*n
  · exact (mul_le_mul_of_nonneg_right (min_le_left (d:ℝ) n) lp).trans
      ((small h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (1/50:ℝ) ≤ 11/10) np.le) pos.le))
  have upper : L ≤ 2 * Real.log d := by
    have z := Real.log_le_log large (show 2*(n:ℝ) ≤ (d:ℝ)*d by exact_mod_cast le_of_not_gt h)
    rw [Real.log_mul dp.ne' dp.ne', ← two_mul] at z
    exact z
  have twenty : 20 ≤ Real.log d := by linarith only [hl, upper]
  let x := min (d:ℝ) n
  have xp : 0 < x := lt_min dp np
  have bd : x * (L - Real.log x) ≤ 2*(n:ℝ) := by
    have e := Real.log_le_self (div_nonneg large.le xp.le)
    rw [Real.log_div large.ne' xp.ne'] at e
    exact (mul_le_mul_of_nonneg_left e xp.le).trans_eq (mul_div_cancel₀ _ xp.ne')
  have lower : x * Real.log x ≤ n * Real.log d :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log xp (min_le_left (d:ℝ) n)) xp.le).trans
      (mul_le_mul_of_nonneg_right (min_le_right (d:ℝ) n) pos.le)
  change x * L ≤ _
  linarith only [bd, lower, mul_le_mul_of_nonneg_left twenty np.le]
