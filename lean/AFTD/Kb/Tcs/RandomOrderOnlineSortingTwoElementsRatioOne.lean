import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineSortingPolicy
import AFTD.Kb.Tcs.RandomOrderExpectedCost
import AFTD.Kb.Tcs.OptSortingCost
import AFTD.Kb.Tcs.OnlineSortingCost
import AFTD.Kb.Tcs.ArrayValues
import AFTD.Kb.Tcs.TrivialOnlineSortingPolicy
import AFTD.Kb.Tcs.ListSortingCost

/-!
# random_order_online_sorting_two_elements_ratio_one

Topic: online_algorithms   Node: 8f3e6cbef0f7

Provenance: original. Related work: folklore

There exists a randomized online sorting policy for placing 2 items into an array of size 4 such that for any input of two distinct real numbers arriving in uniformly random order, the expected sorting cost is at most the optimal offline sorting cost.
-/

def random_order_online_sorting_two_elements_ratio_one_p (t : Fin 2) : Fin 4 := ⟨t.val, by omega⟩

lemma random_order_online_sorting_two_elements_ratio_one_p_0 :
    random_order_online_sorting_two_elements_ratio_one_p 0 = 0 := rfl

lemma random_order_online_sorting_two_elements_ratio_one_p_1 :
    random_order_online_sorting_two_elements_ratio_one_p 1 = 1 := rfl

lemma random_order_online_sorting_two_elements_ratio_one_array_values_0 (y : Fin 2 → ℝ) :
    array_values y random_order_online_sorting_two_elements_ratio_one_p 0 = some (y 0) := by
  dsimp [array_values]
  split_ifs with h
  · congr; ext
    have := Fin.ext_iff.mp (Classical.choose_spec h)
    exact this
  · exact False.elim (h ⟨0, random_order_online_sorting_two_elements_ratio_one_p_0⟩)

lemma random_order_online_sorting_two_elements_ratio_one_array_values_1 (y : Fin 2 → ℝ) :
    array_values y random_order_online_sorting_two_elements_ratio_one_p 1 = some (y 1) := by
  dsimp [array_values]
  split_ifs with h
  · congr; ext
    have := Fin.ext_iff.mp (Classical.choose_spec h)
    exact this
  · exact False.elim (h ⟨1, random_order_online_sorting_two_elements_ratio_one_p_1⟩)

lemma random_order_online_sorting_two_elements_ratio_one_array_values_2 (y : Fin 2 → ℝ) :
    array_values y random_order_online_sorting_two_elements_ratio_one_p 2 = none := by
  dsimp [array_values]
  split_ifs with h
  · rcases h with ⟨⟨i, hi⟩, hi2⟩
    have := Fin.ext_iff.mp hi2
    dsimp [random_order_online_sorting_two_elements_ratio_one_p] at this; omega
  · rfl

lemma random_order_online_sorting_two_elements_ratio_one_array_values_3 (y : Fin 2 → ℝ) :
    array_values y random_order_online_sorting_two_elements_ratio_one_p 3 = none := by
  dsimp [array_values]
  split_ifs with h
  · rcases h with ⟨⟨i, hi⟩, hi2⟩
    have := Fin.ext_iff.mp hi2
    dsimp [random_order_online_sorting_two_elements_ratio_one_p] at this; omega
  · rfl

lemma random_order_online_sorting_two_elements_ratio_one_online_sorting_cost (y : Fin 2 → ℝ) :
    online_sorting_cost y random_order_online_sorting_two_elements_ratio_one_p = |y 0 - y 1| := by
  dsimp [online_sorting_cost]
  have h_range : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [h_range]
  dsimp [List.filterMap]
  rw [random_order_online_sorting_two_elements_ratio_one_array_values_0,
      random_order_online_sorting_two_elements_ratio_one_array_values_1,
      random_order_online_sorting_two_elements_ratio_one_array_values_2,
      random_order_online_sorting_two_elements_ratio_one_array_values_3]
  dsimp [List.filterMap, list_sorting_cost]
  simp

lemma random_order_online_sorting_two_elements_ratio_one_abs_sub_perm
    (x : Fin 2 → ℝ) (π : Equiv.Perm (Fin 2)) :
    |(x ∘ ⇑π) 0 - (x ∘ ⇑π) 1| = |x 0 - x 1| := by
  have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
  generalize ha : π 0 = a
  generalize hb : π 1 = b
  fin_cases a <;> fin_cases b
  · exfalso; apply hne; rw [ha, hb]
  · change |x (π 0) - x (π 1)| = |x 0 - x 1|; rw [ha, hb]; rfl
  · change |x (π 0) - x (π 1)| = |x 0 - x 1|; rw [ha, hb]; exact abs_sub_comm (x 1) (x 0)
  · exfalso; apply hne; rw [ha, hb]

lemma random_order_online_sorting_two_elements_ratio_one_sup'
    (H : (Finset.univ : Finset (Fin 2)).Nonempty) (x : Fin 2 → ℝ) :
    Finset.univ.sup' H x = max (x 0) (x 1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i
    · exact le_max_left (x 0) (x 1)
    · exact le_max_right (x 0) (x 1)
  · apply max_le
    · exact Finset.le_sup' x (Finset.mem_univ 0)
    · exact Finset.le_sup' x (Finset.mem_univ 1)

lemma random_order_online_sorting_two_elements_ratio_one_inf'
    (H : (Finset.univ : Finset (Fin 2)).Nonempty) (x : Fin 2 → ℝ) :
    Finset.univ.inf' H x = min (x 0) (x 1) := by
  apply le_antisymm
  · apply le_min
    · exact Finset.inf'_le x (Finset.mem_univ 0)
    · exact Finset.inf'_le x (Finset.mem_univ 1)
  · apply Finset.le_inf'
    intro i _
    fin_cases i
    · exact min_le_left (x 0) (x 1)
    · exact min_le_right (x 0) (x 1)

lemma random_order_online_sorting_two_elements_ratio_one_opt_cost (x : Fin 2 → ℝ) :
    opt_sorting_cost x = |x 0 - x 1| := by
  dsimp [opt_sorting_cost]
  rw [random_order_online_sorting_two_elements_ratio_one_sup',
      random_order_online_sorting_two_elements_ratio_one_inf']
  rw [max_sub_min_eq_abs]
  exact abs_sub_comm (x 1) (x 0)

/-- For n = 2 elements and array size 4, an online sorting algorithm can achieve competitive ratio 1. -/
theorem random_order_online_sorting_two_elements_ratio_one :
    ∃ R : RandomizedOnlineSortingPolicy 2 4,
      ∀ (x : Fin 2 → ℝ) (hne : ∃ i j : Fin 2, x i ≠ x j),
        random_order_expected_cost R x ≤ opt_sorting_cost x := by
  use trivial_online_sorting_policy 2 4 (by norm_num)
  intro x _
  dsimp [random_order_expected_cost, trivial_online_sorting_policy]
  rw [Fintype.sum_unique]
  have h_p : (fun (t : Fin 2) => (⟨t.val, by omega⟩ : Fin 4)) =
      random_order_online_sorting_two_elements_ratio_one_p := rfl
  rw [h_p]
  have h_cost : ∀ π : Equiv.Perm (Fin 2),
      online_sorting_cost (x ∘ ⇑π) random_order_online_sorting_two_elements_ratio_one_p = |x 0 - x 1| := by
    intro π
    rw [random_order_online_sorting_two_elements_ratio_one_online_sorting_cost]
    exact random_order_online_sorting_two_elements_ratio_one_abs_sub_perm x π
  simp_rw [h_cost]
  rw [Finset.sum_const]
  have h_card : (Finset.univ : Finset (Equiv.Perm (Fin 2))).card = 2 := by
    rw [Finset.card_univ]
    decide
  rw [h_card]
  rw [random_order_online_sorting_two_elements_ratio_one_opt_cost]
  ring_nf
  rfl
