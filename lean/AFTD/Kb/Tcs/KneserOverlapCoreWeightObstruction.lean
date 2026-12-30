import AFTD.Prelude

/-!
# kneser_overlap_core_weight_obstruction

Topic: combinatorics   Node: 6a18b584ad68

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Balanced matching after shifting, complementary pairs on the final even block. Experiment 94778.

Take all pairs of positions zero through six, let H be those through zero and D those outside H meeting positions one or two. On D, assign the value five if present, otherwise six if present and four otherwise. There are six members of H, five assignments to four and four other assignments. For each natural a less than two the number of pairs with more than a or at most a minus three positions in the first 2a+1 positions is strictly less than six plus five minus four. The second alternative means the count plus three is at most a.
-/

open Finset in
theorem kneser_overlap_core_weight_obstruction :
    let K := (range 7).powersetCard 2
    let H := K.filter fun A => 0 ∈ A
    let D := K.filter fun A => A ∉ H ∧ (1 ∈ A ∨ 2 ∈ A)
    let f (A : Finset ℕ) : ℕ := if 5 ∈ A then 5 else if 6 ∈ A then 6 else 4
    H.card = 6 ∧ (D.filter fun A => f A = 4).card = 5 ∧
      (D.filter fun A => f A ≠ 4).card = 4 ∧
      ∀ a < 2, (K.filter fun A => a < (A ∩ range (2*a+1)).card ∨
        (A ∩ range (2*a+1)).card+3 ≤ a).card < 6+5-4 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    interval_cases a <;> decide +kernel
