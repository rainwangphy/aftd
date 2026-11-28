import AFTD.Prelude
import AFTD.Kb.Tcs.Grid57ColumnAgreements
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.Grid57SevenColumnRepetitionBoundViaChoose
import AFTD.Kb.Tcs.BoxPattern

/-!
# grid57_agreements_le_rectangles_add_twenty

Topic: combinatorics   Node: 955698e38352

Provenance: helper lemma. OP-1867: double counting row-pair/color incidences, related to arXiv:2611.19635 section 6.

The total column agreements are at most the number of monochromatic rectangles plus twenty.
-/

theorem grid57_agreements_le_rectangles_add_twenty (f : Fin 5 → Fin 7 → Bool) : (∑ j : Fin 7, grid57_column_agreements f j) ≤ (layer_mono (fun x y (_ : Fin 1) => f x y) 0).card + 20 := by
  let A (x u : Fin 5) (j : Fin 7) := if x < u ∧ f x j = f u j then 1 else 0
  let R (x u : Fin 5) (j k : Fin 7) (c : Bool) := if x < u ∧ j < k ∧ f x j = c ∧ f x k = c ∧ f u j = c ∧ f u k = c then 1 else 0
  have aa : (∑ j, grid57_column_agreements f j) = ∑ x, ∑ u, ∑ j, A x u j := by
    simp only [grid57_column_agreements, Finset.card_filter, Fintype.sum_prod_type, A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  have rr : (layer_mono (fun x y (_ : Fin 1) => f x y) 0).card = ∑ x, ∑ u, ∑ j, ∑ k, ∑ c, R x u j k c := by
    simp only [layer_mono, Finset.card_filter, BoxPattern, Fintype.sum_prod_type, R]
  have per (x u : Fin 5) :
      (∑ j, A x u j) ≤ (∑ j, ∑ k, ∑ c, R x u j k c) + (if x < u then 2 else 0) := by
    by_cases h : x < u
    · let I (j : Fin 7) (c : Bool) := if f x j = c ∧ f u j = c then 1 else 0
      have splitColor (j : Fin 7) : A x u j = ∑ c, I j c := by
        cases hx : f x j <;> cases hu : f u j <;> simp [A, I, h, hx, hu, Fintype.sum_bool]
      have hc (c : Bool) : (∑ j, I j c) ≤ (∑ j, ∑ k, R x u j k c) + 1 := by
        have hh := grid57_seven_column_repetition_bound_via_choose (fun j => decide (f x j = c ∧ f u j = c))
        simpa only [I, R, h, true_and, Finset.card_filter, Fintype.sum_prod_type,
          decide_eq_true_eq, and_assoc, and_left_comm, and_comm] using hh
      simp only [splitColor, Fintype.sum_bool, Finset.sum_add_distrib, if_pos h]
      have ht := hc true
      have hf := hc false
      omega
    · simp [A, R, h]
  have extra : (∑ x : Fin 5, ∑ u : Fin 5, (if x < u then 2 else 0 : ℕ)) = 20 := by decide
  rw [aa, rr, ← extra, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun u _ => per x u)
