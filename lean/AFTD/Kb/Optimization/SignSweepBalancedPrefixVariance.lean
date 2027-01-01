import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermPrefix

/-!
# sign_sweep_balanced_prefix_variance

Topic: submodular   Node: 57ec9b64735a

Provenance: helper lemma. OP-4635, IN-3594. Permutation prefix bound for analyzing Algorithm 2 in arXiv:2612.43047.

For a uniformly random permutation of n elements, half marked, and any k at most n, the mean square of twice the marked count in the first k positions minus k is at most n. The sum form multiplies this bound by n!.
-/

namespace SS

open Finset

-- The terms off the diagonal in each row are equal, and the row sums to zero.
private theorem cross_nonpos {n : ℕ} (w : Fin n → ℝ) (zero : ∑ i, w i = 0)
    {i j : Fin n} (hne : i ≠ j) :
    (∑ π : Equiv.Perm (Fin n), w (π i) * w (π j)) ≤ 0 := by
  let C (l : Fin n) := ∑ π : Equiv.Perm (Fin n), w (π i) * w (π l)
  have total : ∑ l, C l = 0 := by
    unfold C
    rw [sum_comm]
    apply sum_eq_zero
    intro π _
    rw [← mul_sum, Equiv.sum_comp π w, zero, mul_zero]
  have same (l : Fin n) (hl : i ≠ l) : C l = C j := by
    let e : Equiv.Perm (Fin n) := Equiv.swap j l
    let G (π : Equiv.Perm (Fin n)) := w (π i) * w (π j)
    have ei : e i = i := Equiv.swap_apply_of_ne_of_ne hne hl
    have ej : e j = l := Equiv.swap_apply_left _ _
    calc
      C l = ∑ π : Equiv.Perm (Fin n), G (Equiv.mulRight e π) := by
        unfold C
        apply sum_congr rfl
        intro π _
        change w (π i) * w (π l) = w (π (e i)) * w (π (e j))
        rw [ei, ej]
      _ = C j := Equiv.sum_comp (Equiv.mulRight e) G
  change C j ≤ 0
  by_contra! pos
  have posSum : 0 < ∑ l, C l := by
    refine sum_pos' ?_ ⟨j, mem_univ _, pos⟩
    intro l _
    by_cases hl : i = l
    · subst l
      unfold C
      exact sum_nonneg (fun π _ => mul_self_nonneg _)
    · rw [same l hl]
      exact pos.le
  exact (ne_of_gt posSum) total

private theorem moment_bound {n : ℕ} (w : Fin n → ℝ) (zero : ∑ i, w i = 0)
    (unit : ∀ i, w i * w i = 1) (S : Finset (Fin n)) :
    (∑ π : Equiv.Perm (Fin n), (∑ i ∈ S, w (π i))^2) ≤
      (Nat.factorial n : ℝ) * (S.card : ℝ) := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ π : Equiv.Perm (Fin n), w (π i) * w (π j) := by
      simp only [pow_two, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, if i = j then (Nat.factorial n : ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        rw [if_pos rfl]
        apply le_of_eq
        simp only [unit, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      · rw [if_neg h]
        exact cross_nonpos w zero h
    _ = ∑ _i ∈ S, (Nat.factorial n : ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_ite_eq, if_pos hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end SS
open Finset SS

theorem sign_sweep_balanced_prefix_variance {n : ℕ} (A : Finset (Fin n)) (ha : n = 2 * A.card) (k : ℕ) (hk : k ≤ n) :
    (∑ π : Equiv.Perm (Fin n),
      (2 * (((submodular_perm_prefix π k ∩ A).card : ℝ)) - (k : ℝ))^2) ≤
      (Nat.factorial n : ℝ) * (n : ℝ) := by
  let w : Fin n → ℝ := fun x => (if x ∈ A then 2 else 0) - 1
  let S := univ.filter fun i : Fin n => i.val < k
  have evalSign (B : Finset (Fin n)) :
      ∑ i ∈ B, w i = 2 * ((B ∩ A).card : ℝ) - (B.card : ℝ) := by
    unfold w
    rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  have zero : ∑ i, w i = 0 := by
    have size : (n : ℝ) = 2 * (A.card : ℝ) := by exact_mod_cast ha
    rw [evalSign, univ_inter, card_univ, Fintype.card_fin, size, sub_self]
  have unit (i : Fin n) : w i * w i = 1 := by
    unfold w
    split_ifs <;> norm_num
  have pref (π : Equiv.Perm (Fin n)) :
      2 * ((submodular_perm_prefix π k ∩ A).card : ℝ) - (k : ℝ) =
        ∑ i ∈ S, w (π i) := by
    simpa only [submodular_perm_prefix, S, sum_map, Equiv.coe_toEmbedding, card_map,
      Fin.card_filter_val_lt, min_eq_right hk] using (evalSign (submodular_perm_prefix π k)).symm
  simp only [pref]
  refine (moment_bound w zero unit S).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show S.card ≤ n from (card_le_univ S).trans_eq (Fintype.card_fin n))
