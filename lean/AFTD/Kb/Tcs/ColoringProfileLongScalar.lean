import AFTD.Prelude

/-!
# coloring_profile_long_scalar

Topic: information   Node: 51677988a39f

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For positive reals d,u, nonnegative real w and integers 0 < k ≤ b < t, if tw < k d^k u^(t−k) and w ≤ d^t, then tw < b d^b u^(t−b).
-/

theorem coloring_profile_long_scalar
    (t k b : ℕ) (hk : 0 < k) (hkb : k ≤ b) (hbt : b < t)
    (d u w : ℝ) (hd : 0 < d) (hu : 0 < u) (hw : 0 ≤ w)
    (hsmall : t * w < k * d ^ k * u ^ (t-k))
    (hfull : w ≤ d ^ t) :
    t * w < b * d ^ b * u ^ (t-b) := by
  let f (n : ℕ) := (n : ℝ) * d^n * u^(t-n)
  have step (n : ℕ) (hn : n < t) :
      f (n+1) - f n = (((n : ℝ)+1)*d-n*u) * d^n * u^(t-(n+1)) := by
    unfold f
    rw [show t-n = t-(n+1)+1 by omega, pow_succ d, pow_succ u]
    push_cast
    ring
  have bt : (t : ℝ)*w ≤ f t := by
    simp only [f,Nat.sub_self,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_left hfull (by positivity)
  by_cases h : (b : ℝ)*u ≤ (b+1 : ℝ)*d
  · have aux (n : ℕ) (hn : k ≤ n) (hn' : n ≤ b) : (t : ℝ)*w < f n := by
      induction n, hn using Nat.le_induction with
      | base => exact hsmall
      | succ n hn ih =>
        refine (ih (by omega)).trans_le (sub_nonneg.mp ?_)
        rw [step n (by omega)]
        have hb : (n : ℝ) ≤ b := by exact_mod_cast (show n ≤ b by omega)
        have he : 0 ≤ ((n : ℝ)+1)*d - n*u := by
          rcases le_total u d with he|he
          · nlinarith
          · nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)]
        positivity
    exact aux b hkb le_rfl
  have aux (n : ℕ) (hn : b < n) (hn' : n ≤ t) : f n < f b := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply sub_neg.mp
      rw [step b hbt]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.mpr (not_le.mp h)) (by positivity)) (by positivity)
    | succ n hn ih =>
      refine lt_trans (sub_neg.mp ?_) (ih (by omega))
      rw [step n (by omega)]
      have hb : (b : ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
      have hud : d ≤ u := by
        by_contra! hdu
        exact h (by nlinarith)
      have he : ((n : ℝ)+1)*d - n*u < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hud)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he (by positivity)) (by positivity)
  exact bt.trans_lt (aux t hbt le_rfl)
