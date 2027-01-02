import AFTD.Prelude

/-!
# kneser_overlap_cut_loop_failure

Topic: combinatorics   Node: 93cd939fd86d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

In the complementary-pair comparison using a single random threshold for equal levels, the two excluded cases can both fail. For N=8,s=2 the old cost 42 becomes 56 for every outcome. For N=5,s=1 the old cost 12 becomes 14 in expectation.
-/

open Finset in
theorem kneser_overlap_cut_loop_failure :
    let step (u t : ℕ) := if t < u then u+1 else u
    let fee (n r u : ℕ) := (if r < u then 1 else 0) + (if r+u < n then 1 else 0)
    let before (n j h u : ℕ) := (n-1).choose j * fee n j u + (n-1).choose h * fee n h u
    let after (n j h u t : ℕ) := min (n.choose j * fee (n+1) j (step u t))
      (n.choose h * fee (n+1) h (step u t))
    before 8 2 4 4 = 42 ∧ (∀ t ∈ range 8, after 8 2 4 4 t = 56) ∧
    before 5 2 2 3 = 12 ∧ (∑ t ∈ range 5, after 5 2 2 3 t) = 70 := by
  intro step fee before after
  unfold before after fee step
  decide +kernel
