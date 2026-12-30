import AFTD.Prelude

/-!
# kneser_overlap_reflected_prefix_obstruction

Topic: combinatorics   Node: 0c58bb18c322

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiments 94475 and 94476 on the reflected walk upper bound.

In the reflected prefix count for k=4, s=2, let x count membership of the first point and m the number among the first five. Use the rule R(x,m) that m≥4 or both x=1 and m≥2. Any two accepted pairs have first counts summing above one or five-point counts summing above five. The rule is increasing for x≤1. With the reflected count max(m,3−m) the total on the four-subsets of nine points, grouped by x and j=m−x, is 57. For every odd t below nine this exceeds the sum of C(t,i)C(9−t,4−i) over i=0,…,4 with 2i>t or 2i+4<t.
-/

open Finset in
theorem kneser_overlap_reflected_prefix_obstruction :
    let R (x m : ℕ) : Prop := 4 ≤ m ∨ x = 1 ∧ 2 ≤ m
    let val (t : ℕ) := ∑ i ∈ range 5,
      if t < 2*i ∨ 2*i+4 < t then t.choose i * (9-t).choose (4-i) else 0
    let score := ∑ x ∈ range 2, ∑ j ∈ range 5,
      if x+j ≤ 4 ∧ (4 ≤ max (x+j) (3-(x+j)) ∨ x = 1 ∧ 2 ≤ max (x+j) (3-(x+j)))
      then Nat.choose 4 j * Nat.choose 4 (4-(x+j)) else 0
    (∀ x m y n, R x m → R y n → x+y > 1 ∨ m+n > 5) ∧
    (∀ x m y n, x ≤ y → y ≤ 1 → m ≤ n → R x m → R y n) ∧
    score = 57 ∧ ∀ t < 9, t % 2 = 1 → val t < score := by
  intro R val score
  have cnt : score = 57 := by
    unfold score
    decide +kernel
  refine ⟨?_,?_,cnt,?_⟩
  · unfold R
    omega
  · unfold R
    omega
  · intro t ht odd
    rw [cnt]
    unfold val
    interval_cases t <;> first | omega | decide +kernel
