import AFTD.Prelude

/-!
# kneser_overlap_cut_suffix_failure

Topic: combinatorics   Node: 83c9eb278733

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For k=6 and blocks of sizes 5,3,5 take red cutoffs (4,4,3,3) by shared rank. A cut with thresholds (4,3,3,2) has cost 740. Every single threshold on the five tail points together with any r of the three shared points costs at least 760, allowing even the two constant cuts.
-/

open Finset in
theorem kneser_overlap_cut_suffix_failure :
    let a (i : ℕ) := if i < 2 then 4 else 3
    let t (i : ℕ) := if i = 0 then 4 else if i = 3 then 2 else 3
    let D (i j : ℕ) := if i+j ≤ 6 then
      let r := 6-(i+j)
      (Nat.choose 5 j)*((if r < a i then Nat.choose 4 r else 0) +
        (if 1 ≤ r ∧ r+a (3-i) ≤ 5 then Nat.choose 4 (r-1) else 0)) else 0
    let row (i u : ℕ) := ∑ j ∈ range 6, if j < u then D i j else D (3-i) (5-j)
    let score (r m : ℕ) := ∑ i ∈ range (r+1), ∑ w ∈ range (4-r),
      r.choose i * (3-r).choose w * row (i+w) (m-i)
    (∑ i ∈ range 4, Nat.choose 3 i * row i (t i)) = 740 ∧
    (∀ r ∈ range 4, ∀ m ∈ range (7+r), 760 ≤ score r m) := by
  intro a t D row score
  unfold score row t D a
  constructor
  · decide +kernel
  · intro r hr
    rw [mem_range] at hr
    interval_cases r <;> decide +kernel
