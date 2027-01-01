import AFTD.Prelude

/-!
# odd_prime_discount_cost

Topic: graphs   Node: c924ce8a27de

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For positive natural T, natural H ≥ T² and a finite set J of positive integers, the sum over p in J of 1/(p max(H,p)) is at most 9/T.
-/

theorem odd_prime_discount_cost {T H : ℕ} (hT : 0 < T) (hH : T*T ≤ H)
    (J : Finset ℕ) (hb : ∀ p ∈ J, 0 < p) :
    (∑ p ∈ J, 1 / max (H:ℝ) (p:ℝ) / p) ≤ 9 / (T:ℝ) := by
  let f : ℕ → ℝ := fun p => 9 / ((T:ℝ) + p)
  let m := J.sup id + 1
  have sub : J ⊆ Finset.range m := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hp))
  have t : (1:ℝ) ≤ T := by exact_mod_cast hT
  have h : (T:ℝ)*T ≤ H := by exact_mod_cast hH
  calc
    _ ≤ ∑ p ∈ J, (f p - f (p+1)) := by
      apply Finset.sum_le_sum
      intro p hp
      have q : (1:ℝ) ≤ p := by exact_mod_cast hb p hp
      have xp : 0 < (p:ℝ) := by linarith
      have xm : 0 < max (H:ℝ) (p:ℝ) := xp.trans_le (le_max_right _ _)
      have den : ((T:ℝ)+p)*((T:ℝ)+p+1) ≤ 9 * (max (H:ℝ) (p:ℝ) * p) := by
        rcases le_total (p:ℝ) T with hpT|hpT
        · have hm := h.trans (le_max_left (H:ℝ) (p:ℝ))
          have hp1 := le_mul_of_one_le_right xm.le q
          have ht : (T:ℝ)+p+1 ≤ 3*T := by linarith
          have kt : (T:ℝ)+p ≤ 3*T := by linarith
          linarith only [hm,hp1,mul_le_mul kt ht (by positivity) (by positivity)]
        · have hm := mul_le_mul_of_nonneg_right (le_max_right (H:ℝ) (p:ℝ)) xp.le
          have ht : (T:ℝ)+p+1 ≤ 3*p := by linarith
          have kt : (T:ℝ)+p ≤ 3*p := by linarith
          linarith only [hm,mul_le_mul kt ht (by positivity) (by positivity)]
      rw [div_div]
      have eq : f p - f (p+1) = 9 / (((T:ℝ)+p)*((T:ℝ)+p+1)) := by
        simp only [f,Nat.cast_add,Nat.cast_one,← add_assoc]
        field_simp
        ring
      rw [eq]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using den)
    _ ≤ ∑ p ∈ Finset.range m, (f p - f (p+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      apply sub_nonneg.mpr
      dsimp only [f]
      apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9) (by positivity)
      push_cast
      linarith
    _ = f 0 - f m := Finset.sum_range_sub' f m
    _ ≤ 9 / (T:ℝ) := by
      simpa only [f,Nat.cast_zero,add_zero] using
        (sub_le_self (f 0) (by dsimp [f]; positivity : 0 ≤ f m))
