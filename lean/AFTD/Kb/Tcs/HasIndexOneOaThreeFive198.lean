import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryFamily

/-!
# has_index_one_oa_three_five_198

Topic: combinatorics   Node: d6259d8f8e7e

Provenance: helper lemma. Specialization of oa_three_five_ternary_family for the singly-even spectrum in OP-4505.

An orthogonal array of index one, strength three, degree five and order 198 exists.
-/

theorem has_index_one_oa_three_five_198 : has_index_one_oa 3 5 198 := by
  exact oa_three_five_ternary_family 7 1 2 (by decide) (by decide) (by decide)
