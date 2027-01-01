import AFTD.Prelude

/-!
# row_log_potential_loss

Topic: graphs   Node: 3bb482a688f7

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Let m be a nonnegative real mass and w a finite list of weights in [0,1] summing to one. For the potential t log(max(t,1)), splitting m into the shares m w(s) never raises the potential. If m is at least 10 then the loss is at least m times the sum of −w(s) log(max(w(s), 1/10)).
-/

theorem row_log_potential_loss {κ : Type} [Fintype κ] {m : ℝ} (hm : 0 ≤ m)
    (w : κ → ℝ) (hw : ∀ s, 0 ≤ w s) (hs : ∑ s, w s = 1)
    (h1 : ∀ s, w s ≤ 1) :
    (if 10 ≤ m then m * (-(∑ s, w s * Real.log (max (w s) (1/10)))) else 0) +
      ∑ s, (m*w s) * Real.log (max (m*w s) 1) ≤ m * Real.log (max m 1) := by
  classical
  by_cases hl : 10 ≤ m
  · rw [if_pos hl, max_eq_left (by linarith : (1:ℝ) ≤ m)]
    have ht (i : κ) : (m*w i)*Real.log (max (m*w i) 1) ≤
        m*Real.log m*w i + m*(w i * Real.log (max (w i) (1/10))) := by
      have hlo : (0 : ℝ) < m := by linarith
      have hq : 0 < max (w i) (1/10) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hle : max (m*w i) 1 ≤ m * max (w i) (1/10) := by
        apply max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hm)
        exact le_trans (by linarith : (1:ℝ) ≤ m*(1/10)) (mul_le_mul_of_nonneg_left (le_max_right _ _) hm)
      have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hle
      rw [Real.log_mul hlo.ne' hq.ne'] at hlog
      exact (mul_le_mul_of_nonneg_left hlog (mul_nonneg hm (hw i))).trans (le_of_eq (by ring))
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,mul_one] at hsum
    linarith only [hsum]
  rw [if_neg hl,zero_add]
  calc
    _ ≤ ∑ s, m * w s * Real.log (max m 1) := by
      refine Finset.sum_le_sum ?_
      intro s _
      have hle : max (m*w s) 1 ≤ max m 1 := max_le_max (mul_le_of_le_one_right hm (h1 s)) le_rfl
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hle) (mul_nonneg hm (hw s))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum,hs,mul_one]
