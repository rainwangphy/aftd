import AFTD.Prelude

/-!
# op_3197_three_negative_upper_bound

Topic: combinatorics   Node: 63b03b310687

Provenance: formalization of a published result. Source: arXiv:2612.08455, Proof of the MMS conjecture

For every integer k ≥ 3, there exists a tuple of real numbers x : Fin (3 * k + 1) → ℝ with ∑ i, x i ≥ 0 such that the number of subsets A ⊆ Fin (3 * k + 1) of cardinality k satisfying ∑ i ∈ A, x i ≥ 0 is at most Nat.choose (3 * k - 2) k.
-/

lemma op_3197_three_negative_upper_bound_sum_ite_mem {α : Type*} [DecidableEq α] (S : Finset α) (t : Finset α) (a b : ℝ) :
    ∑ i ∈ t, (if i ∈ S then a else b) = ((t ∩ S).card : ℝ) * a + ((t \ S).card : ℝ) * b := by
  rw [← Finset.sum_inter_add_sum_sdiff t S]
  have h1 : ∑ i ∈ t ∩ S, (if i ∈ S then a else b) = ∑ i ∈ t ∩ S, a := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [if_pos hx.2]
  have h2 : ∑ i ∈ t \ S, (if i ∈ S then a else b) = ∑ i ∈ t \ S, b := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [if_neg hx.2]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

lemma op_3197_three_negative_upper_bound_sum_ineq_neg (k m : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) :
    (m : ℝ) * (-(3 * (k : ℝ) - 2)) + ((k - m : ℕ) : ℝ) * 3 < 0 := by
  have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
  rw [hkm]
  have heq : (m : ℝ) * (-(3 * (k : ℝ) - 2)) + ((k : ℝ) - (m : ℝ)) * 3 =
         3 * (k : ℝ) * (1 - (m : ℝ)) - (m : ℝ) := by ring
  rw [heq]
  have hk_pos : 0 ≤ 3 * (k : ℝ) := by positivity
  have hm_le : 1 - (m : ℝ) ≤ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod : 3 * (k : ℝ) * (1 - (m : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos hm_le
  have hm_pos : 0 < (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  linarith

open Finset in
/-- Tightness for OP-3197: For any k ≥ 3, there exists a (3k+1)-tuple of reals with sum at least 0 having at most (3k-2 choose k) nonnegative k-sums. -/
theorem op_3197_three_negative_upper_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin (3 * k + 1) → ℝ, (0 ≤ ∑ i, x i) ∧
      (((univ : Finset (Fin (3 * k + 1))).powersetCard k).filter (fun A => 0 ≤ ∑ i ∈ A, x i)).card ≤
        Nat.choose (3 * k - 2) k := by
  have hcard_univ : 3 ≤ (univ : Finset (Fin (3 * k + 1))).card := by
    rw [card_fin]
    omega
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq hcard_univ
  let x : Fin (3 * k + 1) → ℝ := fun i => if i ∈ S then -(3 * (k : ℝ) - 2) else 3
  use x
  have hsum_all : ∑ i, x i = 0 := by
    have := op_3197_three_negative_upper_bound_sum_ite_mem S (univ : Finset (Fin (3 * k + 1))) (-(3 * (k : ℝ) - 2)) 3
    rw [univ_inter, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin] at this
    rw [this, hS]
    have hcard : 3 * k + 1 - 3 = 3 * k - 2 := by omega
    have hle : 2 ≤ 3 * k := by omega
    rw [hcard, Nat.cast_sub hle]
    push_cast
    ring
  refine ⟨by linarith, ?_⟩
  have hsub : (((univ : Finset (Fin (3 * k + 1))).powersetCard k).filter
      (fun A => 0 ≤ ∑ i ∈ A, x i)) ⊆ (univ \ S).powersetCard k := by
    intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    rcases hA with ⟨⟨-, hAk⟩, hA_sum⟩
    rw [mem_powersetCard]
    refine ⟨?_, hAk⟩
    have h_split := op_3197_three_negative_upper_bound_sum_ite_mem S A (-(3 * (k : ℝ) - 2)) 3
    have h_cards : (A ∩ S).card + (A \ S).card = k := by
      rw [card_inter_add_card_sdiff, hAk]
    have hdiff_card : (A \ S).card = k - (A ∩ S).card := by omega
    have hle_m : (A ∩ S).card ≤ k := by omega
    have h_inter_zero : (A ∩ S).card = 0 := by
      by_contra hc
      have hm1 : 1 ≤ (A ∩ S).card := by omega
      have hneg : ∑ i ∈ A, x i < 0 := by
        change ∑ i ∈ A, (if i ∈ S then -(3 * (k : ℝ) - 2) else 3) < 0
        rw [h_split, hdiff_card]
        exact op_3197_three_negative_upper_bound_sum_ineq_neg k (A ∩ S).card hk hm1 hle_m
      linarith
    rw [card_eq_zero] at h_inter_zero
    intro y hy
    rw [mem_sdiff]
    refine ⟨mem_univ y, fun hyS => ?_⟩
    have : y ∈ A ∩ S := mem_inter.mpr ⟨hy, hyS⟩
    rw [h_inter_zero] at this
    exact notMem_empty y this
  have h_le := card_le_card hsub
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS] at h_le
  have hcard : 3 * k + 1 - 3 = 3 * k - 2 := by omega
  rw [hcard] at h_le
  exact h_le
