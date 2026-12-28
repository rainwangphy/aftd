import AFTD.Prelude

/-!
# half_bundle_fifth_five_plan_obstruction

Topic: fair_division   Node: 1dfab90d22dd

Provenance: helper lemma. OP-4146, IN-3199. The failed local five-outcome rounding for fifth-integral margins in experiment 85806, state/campaigns/subadditive_half_bundle_conditional_lottery_six_sevenths/quarters.md. Three incident rows already contradict the column bound before adding the fourth.

In five plans with three rows, each row has one common column indexed by zero and four private columns. Nonnegative integer entries cannot meet the following requirements simultaneously. In each plan every row sums to eight using at most two positive entries, each private entry is at most four and the sum at the common column is at most seven. Across the five plans each entry must sum to eight.
-/

open Finset

theorem half_bundle_fifth_five_plan_obstruction :
    ¬ ∃ y : Fin 5 → Fin 3 → Fin 5 → ℕ,
      (∀ t i, ∑ j, y t i j = 8) ∧
      (∀ t i, (univ.filter fun j => 0 < y t i j).card ≤ 2) ∧
      (∀ i j, ∑ t, y t i j = 8) ∧
      (∀ t, ∑ i, y t i 0 ≤ 7) ∧
      (∀ t i j, j ≠ 0 → y t i j ≤ 4) := by
  rintro ⟨y,row,two,means,cap,priv⟩
  let used (t : Fin 5) (i : Fin 3) : ℕ := if 0 < y t i 0 then 1 else 0
  have big (t : Fin 5) (i : Fin 3) : 4 * used t i ≤ y t i 0 := by
    unfold used
    split
    · rename_i h
      let S := univ.filter fun j => 0 < y t i j
      have hz : (0 : Fin 5) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
      have small : (S.erase 0).card ≤ 1 := by
        rw [card_erase_of_mem hz]
        exact Nat.sub_le_sub_right (two t i) 1
      have mass : ∑ j ∈ S, y t i j = 8 := by
        rw [← row t i]
        refine sum_subset (subset_univ _) ?_
        intro j hj miss
        exact Nat.eq_zero_of_not_pos fun hp => miss (mem_filter.mpr ⟨hj,hp⟩)
      rw [← add_sum_erase _ _ hz] at mass
      have v : ∑ j ∈ S.erase 0, y t i j ≤ ∑ _j ∈ S.erase 0, 4 :=
        sum_le_sum fun j hj => priv _ _ _ (mem_erase.mp hj).1
      rw [sum_const,smul_eq_mul] at v
      omega
    · simp
  have atMost (t : Fin 5) : ∑ i, used t i ≤ 1 := by
    have h := (sum_le_sum (s := univ) (fun i _ => big t i)).trans (cap t)
    rw [← mul_sum] at h
    omega
  have atLeast (i : Fin 3) : 2 ≤ ∑ t, used t i := by
    have h : ∑ t, y t i 0 ≤ ∑ t, 7 * used t i := by
      apply sum_le_sum
      intro t _
      have v : y t i 0 ≤ 7 :=
        (single_le_sum (f := fun j => y t j 0) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (cap t)
      unfold used
      split <;> omega
    rw [means,← mul_sum] at h
    omega
  have a := sum_le_sum (s := univ) (fun i _ => atLeast i)
  rw [sum_comm (f := fun i t => used t i)] at a
  have b := a.trans (sum_le_sum fun t _ => atMost t)
  simp at b
