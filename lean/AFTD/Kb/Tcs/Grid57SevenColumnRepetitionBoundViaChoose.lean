import AFTD.Prelude

/-!
# grid57_seven_column_repetition_bound_via_choose

Topic: combinatorics   Node: 5e6ed4cf93ce

Provenance: helper lemma. OP-1867: row-pair/color class repetition, related to arXiv:2611.19635 section 6.

For any set of seven column positions, its size is at most one more than the number of increasing pairs it contains.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.all false

theorem grid57_seven_column_repetition_bound_via_choose (g : Fin 7 → Bool) :
    ((Finset.univ : Finset (Fin 7)).filter (fun y => g y = true)).card ≤
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p => p.1 < p.2 ∧ g p.1 = true ∧ g p.2 = true)).card + 1 := by
  let s : Finset (Fin 7) := Finset.univ.filter (fun y => g y = true)
  have hs : s.card ≤ 7 := by
    simpa using Finset.card_le_univ s
  have hp : ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p => p.1 < p.2 ∧ g p.1 = true ∧ g p.2 = true)).card = s.card.choose 2 := by
    rw [← Finset.card_product_filter_lt (s := s)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    simp [s, and_assoc, and_left_comm, and_comm]
  rw [hp]
  change s.card ≤ Nat.choose s.card 2 + 1
  interval_cases hs' : s.card <;> norm_num [hs', Nat.choose]
