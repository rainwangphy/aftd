import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixNonmembershipProb

/-!
# prefix_nonmembership_prob_empty

Topic: combinatorics   Node: 9442f58f31d8

Provenance: helper lemma. arXiv:2612.46904 Lemma 2.1

For any finite type U with decidable equality, the prefix non-membership probability prefix_nonmembership_prob of the empty family of subsets of U is equal to 1.
-/

/-- The prefix non-membership probability of the empty family of subsets is 1. -/
theorem prefix_nonmembership_prob_empty {U : Type*} [Fintype U] [DecidableEq U] :
    prefix_nonmembership_prob (∅ : Finset (Finset U)) = 1 := by
  dsimp [prefix_nonmembership_prob]
  simp
  exact ⟨Nat.factorial_ne_zero _, by positivity⟩
