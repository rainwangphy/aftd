import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.SumWeightedLogTwoCaps
import AFTD.Kb.Tcs.TruncatedLogSumMaxBound

/-!
# odd_prime_row_entropy_gap

Topic: graphs   Node: 677d05cb32aa

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Obstruction in the idealized row model for a fixed list of relative prime spacings.

For finite types let x and y be probability vectors with maxima at i and j respectively, with x strictly positive and y nonnegative. Take natural logarithms. Suppose the entropy of x is at most log 2 + 1/400. Suppose x(i)y(j) ≤ 0.501, x(r)y(j) ≤ 0.251 for r different from i, and x(r)y(s) ≤ 0.126 for r different from i and s different from j. Then the sum over s of −y(s) log(max(y(s), 1/10)) is strictly greater than −log x(i) + 1/64.
-/

theorem odd_prime_row_entropy_gap {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (i : ι) (j : κ)
    (hx : ∀ r, 0 < x r) (hy : ∀ s, 0 ≤ y s)
    (sx : ∑ r, x r = 1) (sy : ∑ s, y s = 1)
    (mx : ∀ r, x r ≤ x i) (my : ∀ s, y s ≤ y j)
    (budget : -(∑ r, x r * Real.log (x r)) ≤ Real.log 2 + 1/400)
    (first : x i * y j ≤ 0.501)
    (two : ∀ r, r ≠ i → x r * y j ≤ 0.251)
    (four : ∀ r, r ≠ i → ∀ s, s ≠ j → x r * y s ≤ 0.126) :
    -Real.log (x i) + 1/64 < -(∑ s, y s * Real.log (max (y s) (1/10))) := by
  classical
  have x0 : ∀ r, 0 ≤ x r := fun r => (hx r).le
  have hmax := sum_weighted_log_two_caps x x i x0 sx hx
    (hx i) le_rfl le_rfl le_rfl (fun r _ => mx r)
  have hlog : -Real.log (x i) ≤ Real.log 2 + 1/400 := by
    linarith only [hmax, budget]
  by_cases hA : 0.625 ≤ x i
  · have hyj : y j ≤ 0.802 := by
      linarith only [first, mul_le_mul_of_nonneg_right hA (hy j)]
    have b := truncated_log_sum_max_bound y j hy sy my (by norm_num) (by norm_num) hyj
    have hc : -Real.log 0.625 + 1/64 <
        -(0.802 * Real.log 0.802 + (1-0.802) * Real.log (1-0.802)) := by num_ineq
    linarith only [b,hc,Real.log_le_log (by norm_num) hA]
  by_cases hB : 0.58 ≤ x i
  · have hall : ∃ r, r ≠ i ∧ 0.34 < x r := by
      by_contra! hnone
      have b := sum_weighted_log_two_caps x x i x0 sx hx
        (u:=0.625) (v:=0.34) (by norm_num) (by norm_num) (le_of_not_ge hA) (le_of_not_ge hA) hnone
      have hc : Real.log 2 + 1/400 <
          -(0.625 * Real.log 0.625 + (1-0.625) * Real.log 0.34) := by num_ineq
      linarith only [budget,b,hc]
    obtain ⟨r,hr,hv⟩ := hall
    have hyj : y j ≤ 0.739 := by
      linarith only [two r hr, mul_le_mul_of_nonneg_right hv.le (hy j)]
    have b := truncated_log_sum_max_bound y j hy sy my (by norm_num) (by norm_num) hyj
    have hc : -Real.log 0.58 + 1/64 <
        -(0.739 * Real.log 0.739 + (1-0.739) * Real.log (1-0.739)) := by num_ineq
    linarith only [b,hc,Real.log_le_log (by norm_num) hB]
  have hall : ∃ r, r ≠ i ∧ 0.4 < x r := by
    by_contra! hnone
    have b := sum_weighted_log_two_caps x x i x0 sx hx
      (u:=0.58) (v:=0.4) (by norm_num) (by norm_num) (le_of_not_ge hB) (le_of_not_ge hB) hnone
    have hc : Real.log 2 + 1/400 <
        -(0.58 * Real.log 0.58 + (1-0.58) * Real.log 0.4) := by num_ineq
    linarith only [budget,b,hc]
  obtain ⟨r,hr,hv⟩ := hall
  have hyj : y j ≤ 0.628 := by
    linarith only [two r hr, mul_le_mul_of_nonneg_right hv.le (hy j)]
  have hy' (s : κ) (hs : s ≠ j) : max (y s) (1/10) ≤ 0.315 := by
    apply max_le _ (by norm_num)
    linarith only [four r hr s hs, mul_le_mul_of_nonneg_right hv.le (hy s)]
  have b := sum_weighted_log_two_caps y (fun s => max (y s) (1/10)) j hy sy
    (fun _ => lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (u:=0.628) (v:=0.315) (by norm_num) (by norm_num) hyj (max_le hyj (by norm_num)) hy'
  have hc : Real.log 2 + 1/400 + 1/64 <
      -(0.628 * Real.log 0.628 + (1-0.628) * Real.log 0.315) := by num_ineq
  linarith only [hlog,b,hc]
