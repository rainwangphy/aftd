import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# conditioned_bernoulli_centered_mixed_moments

Topic: online_algorithms   Node: 85769ab5561e

Provenance: helper lemma. Conditional moment-factorization step in OP-3053.

For a finite activation law whose joint inclusion probabilities through order d+1 factor into its marginals, conditioning on a positive-marginal item i being active makes centered indicator powers on the other items factor whenever their total exponent is at most d.
-/

open Finset

private lemma conditioned_bernoulli_centered_mixed_moments_inner
    {V : Type*} [Fintype V] [DecidableEq V] (μ : Finset V → ℝ) (x : V → ℝ)
    (i : V) (hi : 0 < x i) (d : ℕ)
    (ind : ∀ J : Finset V, J.card ≤ d+1 →
      (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j)
    (T : Finset V) (hiT : i ∉ T) (hcard : (insert i T).card ≤ d+1) :
    (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
      (if T ⊆ R then (1:ℝ) else 0)) = ∏ j ∈ T, x j := by
  have hx : x i ≠ 0 := ne_of_gt hi
  have hterm : ∀ R : Finset V,
      (if i ∈ R then μ R / x i else 0) * (if T ⊆ R then (1:ℝ) else 0)
        = if insert i T ⊆ R then μ R / x i else 0 := by
    intro R
    by_cases hiR : i ∈ R
    · by_cases hTR : T ⊆ R
      · have : insert i T ⊆ R := Finset.insert_subset hiR hTR
        simp [hiR, hTR, this]
      · have hnot : ¬ insert i T ⊆ R := by
          intro h
          exact hTR (Finset.insert_subset_iff.mp h).2
        simp [hiR, hTR, hnot]
    · have hnot : ¬ insert i T ⊆ R := by
        intro h
        exact hiR (Finset.insert_subset_iff.mp h).1
      simp [hiR, hnot]
  calc
    (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
      (if T ⊆ R then (1:ℝ) else 0))
        = ∑ R : Finset V, if insert i T ⊆ R then μ R / x i else 0 := by
          apply Finset.sum_congr rfl
          intro R hR
          exact hterm R
    _ = ∑ R ∈ Finset.univ.filter (fun R => insert i T ⊆ R), μ R / x i := by
          rw [← Finset.sum_filter]
    _ = (∑ R ∈ Finset.univ.filter (fun R => insert i T ⊆ R), μ R) / x i := by
          rw [Finset.sum_div]
    _ = (∏ j ∈ insert i T, x j) / x i := by
          rw [ind (insert i T) hcard]
    _ = (x i * ∏ j ∈ T, x j) / x i := by
          rw [Finset.prod_insert hiT]
    _ = ∏ j ∈ T, x j := by
          rw [mul_div_cancel_left₀ _ hx]

private lemma conditioned_bernoulli_centered_mixed_moments_expand
    {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) (e : V → ℕ)
    (S : Finset V) (hS : S = Finset.univ.filter (fun j => e j ≠ 0)) (R : Finset V) :
    (∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j) =
      ∑ T ∈ S.powerset,
        ((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T,
          ((1 - x j) ^ e j - (-x j) ^ e j)) *
        ∏ j ∈ S \ T, (-x j) ^ e j := by
  subst S
  let c : V → ℝ := fun j => (-x j) ^ e j
  let a : V → ℝ := fun j => (1 - x j) ^ e j - (-x j) ^ e j
  have h1 : (∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j) =
      ∏ j ∈ Finset.univ.filter (fun j => e j ≠ 0), (c j + (if j ∈ R then a j else 0)) := by
    rw [show (∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j) =
        ∏ j, (c j + (if j ∈ R then a j else 0)) from by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hjR : j ∈ R
      · simp [c, a, hjR]
      · have hbase : (0:ℝ) - x j = -x j := by ring
        simp [c, a, hjR, hbase]]
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j hj hjS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
    simp [c, a, hjS]
  rw [h1]
  rw [show (∏ j ∈ Finset.univ.filter (fun j => e j ≠ 0), (c j + (if j ∈ R then a j else 0))) =
      ∏ j ∈ Finset.univ.filter (fun j => e j ≠ 0), ((if j ∈ R then a j else 0) + c j) from by
    apply Finset.prod_congr rfl
    intro j hj
    rw [add_comm]]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  have hpi : (∏ j ∈ T, (if j ∈ R then a j else 0)) =
      (if T ⊆ R then ∏ j ∈ T, a j else 0) := by
    rw [Finset.prod_ite_zero]
    by_cases hTR : T ⊆ R
    · have hmem : ∀ i ∈ T, i ∈ R := fun i hi => hTR hi
      rw [if_pos hmem, if_pos hTR]
    · have hnot : ¬ ∀ i ∈ T, i ∈ R := by
        intro hm
        exact hTR (by simpa [Finset.subset_iff] using hm)
      rw [if_neg hnot, if_neg hTR]
  rw [hpi]
  by_cases hTR : T ⊆ R <;> simp [c, a, hTR]

theorem conditioned_bernoulli_centered_mixed_moments
    {V : Type*} [Fintype V] [DecidableEq V] (μ : Finset V → ℝ) (x : V → ℝ)
    (i : V) (hi : 0 < x i) (d : ℕ)
    (ind : ∀ J : Finset V, J.card ≤ d+1 →
      (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j)
    (e : V → ℕ) (ei : e i = 0) (he : (∑ j, e j) ≤ d) :
    (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
      ∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j) =
      ∏ j, (x j * (1-x j) ^ e j + (1-x j) * (-x j) ^ e j) := by
  let S : Finset V := Finset.univ.filter (fun j => e j ≠ 0)
  let c : V → ℝ := fun j => (-x j) ^ e j
  let a : V → ℝ := fun j => (1 - x j) ^ e j - (-x j) ^ e j
  have hS : S = Finset.univ.filter (fun j => e j ≠ 0) := rfl
  have hiS : i ∉ S := by
    simp [S, ei]
  have hScard : S.card ≤ d := by
    calc
      S.card = ∑ j ∈ S, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ j ∈ S, e j := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.one_le_iff_ne_zero.mpr (by simpa [S] using hj)
      _ ≤ ∑ j, e j := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro j
        exact Nat.zero_le _
      _ ≤ d := he
  have hinner : ∀ T : Finset V, T ⊆ S →
      (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
        (if T ⊆ R then (1:ℝ) else 0)) = ∏ j ∈ T, x j := by
    intro T hT
    apply conditioned_bernoulli_centered_mixed_moments_inner μ x i hi d ind T
    · exact fun hiT => hiS (hT hiT)
    · calc
        (insert i T).card ≤ T.card + 1 := Finset.card_insert_le i T
        _ ≤ S.card + 1 := Nat.add_le_add_right (Finset.card_le_card hT) 1
        _ ≤ d + 1 := Nat.add_le_add_right hScard 1
  have hprod : ∀ R : Finset V,
      (∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j) =
        ∑ T ∈ S.powerset, ((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T, a j) *
          ∏ j ∈ S \ T, c j := by
    intro R
    simpa [c, a] using conditioned_bernoulli_centered_mixed_moments_expand x e S hS R
  calc
    (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
      ∏ j, ((if j ∈ R then (1:ℝ) else 0) - x j) ^ e j)
        = ∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
            (∑ T ∈ S.powerset, ((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T, a j) *
              ∏ j ∈ S \ T, c j) := by
          apply Finset.sum_congr rfl
          intro R hR
          rw [hprod R]
    _ = ∑ R : Finset V, ∑ T ∈ S.powerset,
            (if i ∈ R then μ R / x i else 0) *
              (((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T, a j) *
                ∏ j ∈ S \ T, c j) := by
          apply Finset.sum_congr rfl
          intro R hR
          rw [Finset.mul_sum]
    _ = ∑ T ∈ S.powerset, ∑ R : Finset V,
            (if i ∈ R then μ R / x i else 0) *
              (((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T, a j) *
                ∏ j ∈ S \ T, c j) := by
          rw [Finset.sum_comm]
    _ = ∑ T ∈ S.powerset, (∏ j ∈ T, a j * x j) * ∏ j ∈ S \ T, c j := by
          apply Finset.sum_congr rfl
          intro T hT
          calc
            (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
                (((if T ⊆ R then (1:ℝ) else 0) * ∏ j ∈ T, a j) *
                  ∏ j ∈ S \ T, c j))
                = ∑ R : Finset V,
                    ((if i ∈ R then μ R / x i else 0) *
                      (if T ⊆ R then (1:ℝ) else 0)) *
                      ((∏ j ∈ T, a j) * ∏ j ∈ S \ T, c j) := by
                  apply Finset.sum_congr rfl
                  intro R hR
                  ring
            _ = (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
                    (if T ⊆ R then (1:ℝ) else 0)) *
                  ((∏ j ∈ T, a j) * ∏ j ∈ S \ T, c j) := by
                  rw [Finset.sum_mul]
            _ = ((∏ j ∈ T, a j) * ∏ j ∈ S \ T, c j) *
                  (∑ R : Finset V, (if i ∈ R then μ R / x i else 0) *
                    (if T ⊆ R then (1:ℝ) else 0)) := by
                  ring
            _ = ((∏ j ∈ T, a j) * ∏ j ∈ S \ T, c j) * (∏ j ∈ T, x j) := by
                  rw [hinner T (Finset.mem_powerset.mp hT)]
            _ = (∏ j ∈ T, a j * x j) * ∏ j ∈ S \ T, c j := by
                  rw [show ((∏ j ∈ T, a j) * ∏ j ∈ S \ T, c j) * (∏ j ∈ T, x j) =
                      ((∏ j ∈ T, a j) * (∏ j ∈ T, x j)) * ∏ j ∈ S \ T, c j by ring]
                  rw [Finset.prod_mul_distrib]
    _ = ∏ j ∈ S, (a j * x j + c j) := by
          rw [← Finset.prod_add]
    _ = ∏ j ∈ S, (x j * (1 - x j) ^ e j + (1 - x j) * (-x j) ^ e j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [c, a]
          ring
    _ = ∏ j, (x j * (1 - x j) ^ e j + (1 - x j) * (-x j) ^ e j) := by
          apply Finset.prod_subset (Finset.subset_univ S)
          intro j hj hjS
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
          simp [hjS]
