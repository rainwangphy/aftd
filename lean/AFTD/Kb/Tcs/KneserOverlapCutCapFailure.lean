import AFTD.Prelude

/-!
# kneser_overlap_cut_cap_failure

Topic: combinatorics   Node: 99fc20a725f3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For k=9 and blocks 12,5,3 with red cutoffs (8,7,7,7,6,6) by shared rank, the constant cut threshold two costs 109560. Any threshold sequence keeping the accepted red rank at the empty shared trace at most the larger of the two proposed caps costs at least 109890, even without antitonicity.
-/

open Finset in
theorem kneser_overlap_cut_cap_failure :
    let a (i : ℕ) := if i = 0 then 8 else if i < 4 then 7 else 6
    let D (i j : ℕ) := if i+j ≤ 9 then
      let r := 9-(i+j)
      (Nat.choose 5 i)*(Nat.choose 3 j)*((if r < a i then Nat.choose 11 r else 0) +
        (if 1 ≤ r ∧ r+a (5-i) ≤ 12 then Nat.choose 11 (r-1) else 0)) else 0
    let row (i u : ℕ) := ∑ j ∈ range 4, if j < u then D i j else D (5-i) (3-j)
    (∑ i ∈ range 6, row i 2) = 109560 ∧
      ∀ t : ℕ → ℕ, (∀ i ∈ range 6, t i ≤ 4) →
        (9-t 0 ≤ max (12-a 5) (a 0-1-2)) → 109890 ≤ ∑ i ∈ range 6, row i (t i) := by
  intro a D row
  constructor
  · unfold row D a
    decide +kernel
  intro t upper cap
  let low (i : ℕ) := if i = 0 then 1485 else if i = 5 then 1155 else
    if i = 1 ∨ i = 4 then 11385 else 42240
  have aux : ∀ i ∈ range 6, ∀ u ∈ range 5, (i = 0 → 9-u ≤ max (12-a 5) (a 0-1-2)) →
      low i ≤ row i u := by
    unfold low row D a
    decide +kernel
  have eq : 109890 = ∑ i ∈ range 6, low i := by unfold low; decide +kernel
  rw [eq]
  apply sum_le_sum
  intro i hi
  exact aux i hi (t i) (mem_range.mpr (Nat.lt_succ_of_le (upper i hi))) (by intro h; subst i; exact cap)
