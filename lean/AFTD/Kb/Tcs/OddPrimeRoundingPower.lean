import AFTD.Prelude

/-!
# odd_prime_rounding_power

Topic: graphs   Node: bdd722739bdd

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. A multiplicative majorant for the rounding cost on a common divisor.

Let x and d be real numbers with x ≥ 64 and 2 ≤ d ≤ x. Then d to the power log(2)/log(x) is at least 1 + d/x.
-/

theorem odd_prime_rounding_power {x d : ℝ} (hx : 64 ≤ x)
    (hd : 2 ≤ d) (hdx : d ≤ x) :
    1 + d / x ≤ d ^ (Real.log 2 / Real.log x) := by
  let s := Real.log 2 / Real.log x
  have x0 : 0 < x := by linarith
  have xl : 0 < Real.log x := Real.log_pos (by linarith)
  have a : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have b : Real.log x ≤ x/8 := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < x/64 by positivity)
    rw [Real.log_div x0.ne' (by norm_num),show (64:ℝ) = 2^6 by norm_num,Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have lo : 1 + 2 / x ≤ (2:ℝ)^s := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hc : 2/x ≤ Real.log 2 * s := by
      unfold s
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ x0 xl).mpr
      have h : (1:ℝ)/2 * (1/2) ≤ Real.log 2 * Real.log 2 :=
        mul_self_le_mul_self (by norm_num) a
      linarith [mul_le_mul_of_nonneg_right h x0.le]
    linarith
  have hi : x ^ s = 2 := by
    rw [Real.rpow_def_of_pos x0,show Real.log x * s = Real.log 2 from
      mul_div_cancel₀ _ xl.ne',Real.exp_log (by norm_num)]
  have hs : s ≤ 1 := (div_le_one xl).mpr (Real.log_le_log (by norm_num) (by linarith))
  let u := (x-d)/(x-2)
  let v := (d-2)/(x-2)
  have hh : 0 < x-2 := by linarith
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hdx) hh.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hd) hh.le
  have h1 : u+v = 1 := by unfold u v; field_simp; ring
  have h2 : u*2+v*x = d := by unfold u v; field_simp; ring
  have hc := (Real.concaveOn_rpow (show 0 ≤ s by unfold s; positivity) hs).2
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show x ∈ Set.Ici 0 from x0.le) hu hv h1
  simp only [smul_eq_mul,h2,hi] at hc
  apply le_trans _ hc
  have h3 : 1 + d / x = u*(1 + 2/x)+v*2 := by
    unfold u v
    field_simp
    ring
  rw [h3]
  exact add_le_add (mul_le_mul_of_nonneg_left lo hu) le_rfl
