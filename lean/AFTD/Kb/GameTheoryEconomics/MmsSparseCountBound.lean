import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape

/-!
# mms_sparse_count_bound

Topic: fair_division   Node: 88af1a8ee09a

Provenance: helper lemma. OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/sparse_retry.md and experiment 78969. Two levels of adaptive bids for ordinary n-way shares. Compare the incidence-three case subadditive_half_mms_three_interested and the pair overlap bounds in subadditive_half_mms_large_popular_goods.

For natural n, s and positive T with n at most 2000 T and 40000 s at most T, take all vectors of n natural numbers bounded by T with sum T. The sum over these vectors of (3/4) to the power T plus 49 times the number of positive coordinates minus 10000 s is strictly below one.
-/

namespace MmsSparseCounts
open Finset MmsRetryBox

lemma discount {s T : ℕ} (hs : 40000*s ≤ T) :
    (3/4:ℝ)^(T - 10000*s) ≤ (9/10:ℝ)^T * (9/10:ℝ)^T := by
  rw [← mul_pow]
  refine (pow_le_pow_iff_left₀ ?_ ?_ (show (4:ℕ) ≠ 0 by decide)).mp ?_
  · positivity
  · positivity
  rw [← pow_mul, ← pow_mul]
  calc
    _ ≤ (3/4:ℝ)^(3*T) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ ((9/10:ℝ) * (9/10))^(T*4) := by
      rw [Nat.mul_comm T 4, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

lemma growth (k : ℕ) (hk : k ≤ 2000) :
    (1 + 1/100000:ℝ)^k ≤ 1 + (k:ℝ)/50000 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k:ℝ) ≤ 2000 := by exact_mod_cast (show k ≤ 2000 by omega)
    rw [pow_succ,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 1 + 1/100000)).trans
      (by linarith only [h])

lemma geometric (k : ℕ) : (∑ i : Fin k, (9/10:ℝ)^(i:ℕ)) ≤ 10 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← sum_mul]
    linarith

end MmsSparseCounts

open Finset MmsRetryBox in
theorem mms_sparse_count_bound {n s T : ℕ} (ht : 0 < T)
    (hi : n ≤ 2000*T) (hs : 40000*s ≤ T) :
    ∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (3/4:ℝ)^(T + 49*(univ.filter fun i => c i ≠ 0).card - 10000*s) < 1 := by
  let f (i : Fin (T+1)) := (9/10:ℝ)^(i:ℕ) * (if i ≠ 0 then (3/4:ℝ)^49 else 1)
  have f0 (i) : 0 ≤ f i := by unfold f; split <;> positivity
  have single : ∑ i, f i ≤ 1 + 1/100000 := by
    have head : f 0 = 1 := by simp [f]
    have tail (i : Fin T) : f i.succ = (9/10:ℝ)^(i:ℕ) * (9/10) * (3/4)^49 := by
      simp [f,pow_succ]
    rw [Fin.sum_univ_succ, head]
    simp only [tail, ← sum_mul]
    exact (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (MmsSparseCounts.geometric T) (by norm_num : (0:ℝ) ≤ 9/10))
      (by positivity : (0:ℝ) ≤ (3/4)^49))).trans (by norm_num)
  calc
    _ ≤ ∑ c : State n T, (9/10:ℝ)^T * ∏ i, f (c i) := by
      rw [sum_filter]
      refine sum_le_sum fun c _ => ?_
      by_cases hc : numUsed c = T
      · rw [if_pos hc]
        have eq : (T + 49*(univ.filter fun i => c i ≠ 0).card - 10000*s) =
            (T - 10000*s) + 49*(univ.filter fun i => c i ≠ 0).card := by omega
        unfold numUsed at hc
        unfold f
        rw [eq, pow_add, pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, hc,
          ← prod_filter, prod_const, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (MmsSparseCounts.discount hs) (by positivity)
      · rw [if_neg hc]
        exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => f0 _)
    _ = (9/10:ℝ)^T * (∑ i, f i)^n := by
      rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin n => f)]
      simp
    _ ≤ (9/10:ℝ)^T * (1 + 1/100000:ℝ)^(2000*T) := by
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (sum_nonneg fun i _ => f0 i) single _).trans
          (pow_le_pow_right₀ (by norm_num) hi)) (by positivity)
    _ < 1 := by
      rw [pow_mul, ← mul_pow]
      have small : (1 + 1/100000:ℝ)^2000 ≤ 21/20 :=
        (MmsSparseCounts.growth 2000 le_rfl).trans (by norm_num)
      exact pow_lt_one₀ (by positivity)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 9/10))
          (by norm_num)) ht.ne'
