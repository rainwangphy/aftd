import AFTD.Prelude

/-!
# kneser_overlap_cut_response_failure

Topic: combinatorics   Node: fdf7ceb3f2d1

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

In the two-block test with k=4, s=2 and T strict majority on the last five positions, count accepted four-sets twice when at least two points lie in the first five. For the rule on the first five with weights 3,1,1,1,1 the binomial sum is 150. For an ordinary majority on the first 2a+1 positions, a<4, the sums are at most 148 with equality at zero.
-/

open Finset in
theorem kneser_overlap_cut_response_failure :
    let J := Icc 2 4
    let M (a : ℕ) := 2 * ∑ j ∈ J, if 2*a+1 ≤ 5 then
      (Nat.choose 5 (4-j)) * ∑ i ∈ range (j+1),
        if a < i then (2*a+1).choose i * (5-(2*a+1)).choose (j-i) else 0
      else (Nat.choose 5 j) * ∑ i ∈ range (4-j+1),
        if a < j+i then (2*a+1-5).choose i * (10-(2*a+1)).choose (4-j-i) else 0
    let marked := 2 * ∑ j ∈ J, (Nat.choose 5 (4-j)) * (if j = 4 then 5 else Nat.choose 4 (j-1))
    marked = 150 ∧ M 0 = 148 ∧ ∀ a < 4, M a ≤ 148 := by
  intro J M marked
  unfold marked M J
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a h
  interval_cases a <;> decide +kernel
