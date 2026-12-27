import AFTD.Prelude

/-!
# balanced_chain_count_moment

Topic: combinatorics   Node: 33b93e9d225f

Provenance: helper lemma. OP-4444, arXiv:2612.39219 §§2, 6 and 7. Helper for balanced_chain_projection_product and the size question balanced_chain_quadratic.

For a function f from b indices to the natural numbers with b positive, and a natural number t, the fifth power of its image size is at most 4096 times the sum of b and the sum over all indices j of the fourth powers of 2f(j)−t, computed over the reals.
-/

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_count_moment {b : ℕ} (f : Fin b → ℕ) (t : ℕ) (hb : 0 < b) :
    (((univ.image f).card : ℝ))^5 ≤ 4096 * ((b : ℝ) + ∑ j, (2 * (f j : ℝ) - t)^4) := by
  let m := (univ.image f).card
  change (m : ℝ)^5 ≤ 4096 * ((b : ℝ) + ∑ j, (2 * (f j : ℝ) - t)^4)
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hn : 0 ≤ ∑ j, (2 * (f j : ℝ) - t)^4 :=
    sum_nonneg (fun _ _ => by positivity)
  by_cases small : m ≤ 4
  · have h4 : (m : ℝ) ≤ 4 := by exact_mod_cast small
    linarith only [pow_le_pow_left₀ hm h4 5, hb', hn]
  let J := univ.filter (fun j => 4*t + m ≤ 8*f j ∨ 8*f j + m ≤ 4*t)
  let I := Icc ((4*t-m)/8) ((4*t+m)/8)
  have cover : univ.image f ⊆ I ∪ J.image f := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    by_cases h : 4*t + m ≤ 8*f j ∨ 8*f j + m ≤ 4*t
    · exact mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨hj, h⟩))
    · apply mem_union_left
      unfold I
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsize : m ≤ I.card + J.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hcount : m ≤ 4 * J.card := by
    unfold I at hsize
    rw [Nat.card_Icc] at hsize
    omega
  have hsum : ∑ _j ∈ J, (m : ℝ)^4 ≤ ∑ j ∈ J, 256 * (2 * (f j : ℝ) - t)^4 := by
    apply sum_le_sum
    intro j hj
    rcases (mem_filter.mp hj).2 with h | h
    · have h' : 4 * (t : ℝ) + m ≤ 8 * (f j : ℝ) := by exact_mod_cast h
      have h'' : (m : ℝ) ≤ 8 * (f j : ℝ) - 4 * t := by linarith only [h']
      exact (pow_le_pow_left₀ hm h'' 4).trans_eq (by ring)
    · have h' : 8 * (f j : ℝ) + m ≤ 4 * (t : ℝ) := by exact_mod_cast h
      have h'' : (m : ℝ) ≤ 4 * (t : ℝ) - 8 * (f j : ℝ) := by linarith only [h']
      exact (pow_le_pow_left₀ hm h'' 4).trans_eq (by ring)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hall : ∑ j ∈ J, (2 * (f j : ℝ) - t)^4 ≤ ∑ j, (2 * (f j : ℝ) - t)^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => by positivity)
  have hc : (m : ℝ) ≤ 4 * (J.card : ℝ) := by exact_mod_cast hcount
  have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hm 4)
  rw [← pow_succ', mul_assoc] at hmul
  norm_num at hmul
  linarith only [hmul, hsum, hall, hn, hb']
