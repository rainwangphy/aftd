import AFTD.Prelude

/-!
# alternating_tverberg_weights

Topic: combinatorics   Node: 4f9c552e7dda

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

If the deficit at a coordinate is greater than the sum of all positive parts, distribute the negative of the row sum in strictly positive proportions to make all other coordinates positive.
-/

set_option maxHeartbeats 1600000

/-- If the deficit at a coordinate is greater than the sum of all positive parts, distribute the negative of the row sum in strictly positive proportions to make all other coordinates positive. -/
theorem alternating_tverberg_weights {r : ℕ} (c : Fin r) (f : Fin r → ℝ)
    (h : (∑ i, max (f i) 0) < -f c) :
    ∃ w : Fin r → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ i, i ≠ c → 0 < f i - w i * (∑ j, f j) := by
  classical
  let a (i) := if i=c then (0:ℝ) else max (-f i) 0
  let t := -(∑ j, f j)
  have ha (i) : 0 ≤ a i := by unfold a; split; exact le_rfl; exact le_max_right _ _
  have hat : ∑ i, a i < t := by
    have hneg : f c < 0 := neg_pos.mp
      ((Finset.sum_nonneg (fun _ _ => le_max_right _ _)).trans_lt h)
    have he (i) : a i = max (f i) 0 - f i + (if i=c then f c else 0) := by
      by_cases hi : i = c
      · subst i
        simp [a,max_eq_right hneg.le]
      simp only [a,if_neg hi,add_zero]
      rcases le_total (f i) 0 with h'|h'
      · rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_sub]
      · rw [max_eq_left h',max_eq_right (neg_nonpos.mpr h'),sub_self]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    unfold t
    linarith
  have ht : 0 < t := (Finset.sum_nonneg fun i _ => ha i).trans_lt hat
  let b := (t-∑ i, a i)/(r:ℝ)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (Nat.zero_le c.val).trans_lt c.isLt
  have hb : 0 < b := div_pos (sub_pos.mpr hat) hr'
  let w (i) := (b+a i)/t
  refine ⟨w,fun i => div_pos (add_pos_of_pos_of_nonneg hb (ha i)) ht,?_,?_⟩
  · simp only [w,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    unfold b
    rw [mul_div_cancel₀ _ hr'.ne',sub_add_cancel,div_self ht.ne']
  · intro i hi
    have hx : -f i ≤ a i := by rw [show a i = max (-f i) 0 by simp [a,hi]]; exact le_max_left _ _
    rw [show ∑ j, f j = -t from (neg_neg _).symm,mul_neg,sub_neg_eq_add]
    unfold w
    rw [div_mul_cancel₀ _ ht.ne']
    linarith
