import AFTD.Prelude

/-!
# kneser_overlap_positive_part_obstruction

Topic: combinatorics   Node: d3347b444b1c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. One marked color against arbitrary cross-intersecting tail sections. Experiments 94703 and 94723.

Define D(j) on natural ranks to be binomial(13,j) for j≤5, binomial(12,j) for 6≤j≤7, and zero above seven. Set R(j)=min(D(j),D(11−j)) when j<6 and D(j) otherwise. The sum of R(j) times binomial(12,12−j) over j=0 through 12 equals 2566773. For every natural a<12 this is strictly below the sum of binomial(2a+1,a−i) times binomial(2(12−a),12−a+i) over natural i<min(2,a+1). For every natural l≤6 the same sum defining the cost, replacing R(j) by D(11−j) for j<l and by D(j) for all remaining j, is at least the cost plus 38115.
-/

open Finset in
theorem kneser_overlap_positive_part_obstruction :
    let D (j : ℕ) := if j ≤ 5 then Nat.choose 13 j else if j ≤ 7 then Nat.choose 12 j else 0
    let R (j : ℕ) := if j < 6 then min (D j) (D (11-j)) else D j
    let cost := ∑ j ∈ range 13, R j * Nat.choose 12 (12-j)
    cost = 2566773 ∧
    (∀ a < 12, cost < ∑ i ∈ range (min 2 (a+1)),
      (2*a+1).choose (a-i) * (2*(12-a)).choose (12-a+i)) ∧
    (∀ l ≤ 6, cost + 38115 ≤
      ∑ j ∈ range 13, (if j < l then D (11-j) else D j) * Nat.choose 12 (12-j)) := by
  intro D R cost
  have eq : cost = 2566773 := by
    unfold cost R D
    decide +kernel
  refine ⟨eq,?_,?_⟩
  · intro a ha
    rw [eq]
    interval_cases a <;> decide +kernel
  intro l hl
  rw [eq]
  unfold D
  interval_cases l <;> decide +kernel
