import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveOddPrimeFamily

/-!
# has_index_one_oa_three_five_350

Topic: combinatorics   Node: 483d0a67a820

Provenance: helper lemma. OP-4505. Specialization of the odd-characteristic one-hole construction at a singly even order.

An index-one orthogonal array of strength three, degree five and order 350 exists.
-/

theorem has_index_one_oa_three_five_350 : has_index_one_oa 3 5 350 := by
  exact oa_three_five_odd_prime_family 7 1 7 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)
