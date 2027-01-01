import AFTD.Prelude

/-!
# odd_prime_band_multiple

Topic: graphs   Node: 939ede8a8679

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

If n ≥ 20000, r is positive, r² < 2n and r⁵ ≥ (2n)², at most (4/5)n r^(log(2)/log(2n)−1) odd positive integers below 2n are multiples of r.
-/

theorem odd_prime_band_multiple {n r : ℕ} (hn : 20000 ≤ n) (hr : 0 < r)
    (small : r*r < 2*n) (band : (2*n)^2 ≤ r^5) :
    (((Finset.range n).filter fun i => r ∣ 2*i+1).card : ℝ) ≤
      (4/5:ℝ)*n*(r:ℝ)^(Real.log 2 / Real.log (2*n) - 1) := by
  let A := (Finset.range n).filter fun i => r ∣ 2*i+1
  have cnt : A.card ≤ (2*n+r)/(2*r) := by
    let f (i : ℕ) := (2*i+1)/r/2
    have hf (i : ℕ) (hi : i ∈ A) : 2*i+1 = r*(2*f i+1) := by
      obtain ⟨c,hc⟩ := (Finset.mem_filter.mp hi).2
      have ho : Odd (r*c) := ⟨i,hc.symm⟩
      obtain ⟨k,hk⟩ := (Nat.odd_mul.mp ho).2
      unfold f
      rw [hc,Nat.mul_div_cancel_left _ hr,hk]
      congr 1
      omega
    rw [← Finset.card_range ((2*n+r)/(2*r))]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      apply Finset.mem_range.mpr
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      calc
        (f i + 1)*(2*r) = r*(2*f i+1)+r := by ring
        _ ≤ _ := by rw [← hf i hi]; omega
    intro i hi j hj heq
    have hi' := hf i hi
    rw [heq,← hf j hj] at hi'
    omega
  have lim : (A.card:ℝ) * (2*r) ≤ 2*n+r := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mp cnt
  have nr : (20000:ℝ) ≤ n := by exact_mod_cast hn
  have rr : (r:ℝ)*r < 2*n := by exact_mod_cast small
  have rp : (0:ℝ) < r := by positivity
  have np : (0:ℝ) < 2*n := by linarith only [nr]
  have lp : 0 < Real.log (2*(n:ℝ)) := Real.log_pos (by linarith only [nr])
  let s := Real.log 2 / Real.log (2*(n:ℝ))
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by norm_num)) lp.le
  have top : (2*(n:ℝ))^s = 2 := by
    rw [Real.rpow_def_of_pos np,show Real.log (2*(n:ℝ)) * s = Real.log 2 from
      mul_div_cancel₀ _ lp.ne',Real.exp_log (by norm_num)]
  have power_switch (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x^k)^s = (x^s)^k := by
    rw [← Real.rpow_natCast_mul hx,mul_comm (k:ℝ) s,Real.rpow_mul_natCast hx]
  have powbd := Real.rpow_le_rpow (sq_nonneg (2*(n:ℝ)))
    (show (2*(n:ℝ))^2 ≤ (r:ℝ)^5 by exact_mod_cast band) hs
  rw [power_switch _ np.le 2,power_switch _ rp.le 5,top] at powbd
  have gain : (13:ℝ)/10 ≤ (r:ℝ)^s := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 13/10)
      (by positivity : 0 ≤ (r:ℝ)^s) (by decide : (5:ℕ) ≠ 0)).mp
    exact le_trans (by norm_num : ((13:ℝ)/10)^5 ≤ 2^2) powbd
  rw [Real.rpow_sub rp,Real.rpow_one,← mul_div_assoc,le_div_iff₀ rp]
  change (A.card:ℝ)*r ≤ (4/5:ℝ)*n*(r:ℝ)^s
  linarith only [lim,nr,rr,sq_nonneg ((r:ℝ)-100),
    mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg n)]
