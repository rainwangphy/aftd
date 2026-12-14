import AFTD.Prelude
import AFTD.Kb.Tcs.PriorAwareUniformContentionValue

/-!
# prior_aware_uniform_contention_value_mul_sum_le_truncated_count

Topic: online_algorithms   Node: 979ce67e6a30

Provenance: helper lemma. helper lemma for OP-3549, knowledgebase: the capacity (rank-cut) upper bound on the prior-aware value from a single activation law

For all natural numbers t, k, n with k ≤ n, every x : Fin n → ℝ with all values in [0,1] and sum at most k, and every μ : Finset (Fin n) → ℝ that is nonnegative, sums to 1 and satisfies, for every J with J.card ≤ max 1 t, that the sum of μ R over the sets R containing J equals the product of x j over j in J: the prior-aware uniform contention value A_t(k) times the sum of the x i is at most the sum over all R of μ R times min(k, R.card). In words, one t-wise independent law with active count N bounds the value by E[min(N,k)]/E[N].
-/

open Finset in
theorem prior_aware_uniform_contention_value_mul_sum_le_truncated_count
    (t k n : ℕ) (hn : k ≤ n) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hsum : (∑ i, x i) ≤ k)
    (μ : Finset (Fin n) → ℝ) (hμ0 : ∀ R, 0 ≤ μ R) (hμ1 : (∑ R, μ R) = 1)
    (hμJ : ∀ J : Finset (Fin n), J.card ≤ max 1 t →
      (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j) :
    prior_aware_uniform_contention_value t k * (∑ i, x i) ≤
      ∑ R : Finset (Fin n), μ R * ((min k R.card : ℕ) : ℝ) := by
  classical
  have hX0 : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => (hx i).1
  have hB0 : 0 ≤ ∑ R : Finset (Fin n), μ R * ((min k R.card : ℕ) : ℝ) :=
    sum_nonneg fun R _ => mul_nonneg (hμ0 R) (Nat.cast_nonneg _)
  -- each admissible constant satisfies the bound
  have key : ∀ c : ℝ, (∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
          (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
          (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
          ∀ i : Fin n, 0 < x i → c * x i ≤
            ∑ R : Finset (Fin n), μ R * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), σ R S)) →
      c * (∑ i, x i) ≤ ∑ R : Finset (Fin n), μ R * ((min k R.card : ℕ) : ℝ) := by
    rintro c ⟨σ, hp, hnorm, hf, hσ⟩
    let f := fun (R : Finset (Fin n)) (i : Fin n) =>
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), σ R S
    have row (R : Finset (Fin n)) : (∑ i : Fin n, f R i) ≤ (min k R.card : ℕ) := by
      have count (S : Finset (Fin n)) :
          (∑ i : Fin n, if i ∈ S then σ R S else 0) = (S.card : ℝ) * σ R S := by
        rw [← sum_filter]
        simp
      have bound (S : Finset (Fin n)) :
          (S.card : ℝ) * σ R S ≤ (min k R.card : ℕ) * σ R S := by
        by_cases h : S ⊆ R ∧ S.card ≤ k
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_min h.2 (card_le_card h.1)) (hp R S)
        · rw [hf R S h, mul_zero, mul_zero]
      simp only [f, sum_filter]
      rw [sum_comm]
      simp only [count]
      have h := sum_le_sum (s := univ) (fun S _ => bound S)
      rwa [← mul_sum, hnorm, mul_one] at h
    have each (i : Fin n) : c * x i ≤ ∑ R : Finset (Fin n), μ R * f R i := by
      rcases (hx i).1.lt_or_eq with h | h
      · exact hσ i h
      · rw [← h, mul_zero]
        exact sum_nonneg fun R _ => mul_nonneg (hμ0 R)
          (sum_nonneg fun S _ => hp R S)
    calc c * (∑ i, x i) = ∑ i, c * x i := mul_sum _ _ _
      _ ≤ ∑ i, ∑ R : Finset (Fin n), μ R * f R i := sum_le_sum fun i _ => each i
      _ = ∑ R : Finset (Fin n), μ R * ∑ i, f R i := by
          rw [sum_comm]; simp only [mul_sum]
      _ ≤ _ := sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (row R) (hμ0 R)
  rcases hX0.lt_or_eq with hpos | hzero
  · rw [← le_div_iff₀ hpos]
    unfold prior_aware_uniform_contention_value
    apply Real.sSup_le
    · intro c hc
      rw [le_div_iff₀ hpos]
      exact key c (hc.2 n hn x hx hsum μ hμ0 hμ1 hμJ)
    · exact div_nonneg hB0 hpos.le
  · rw [← hzero, mul_zero]; exact hB0
