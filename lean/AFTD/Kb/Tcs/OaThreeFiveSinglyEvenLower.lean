import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveTwo
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveSix

/-!
# oa_three_five_singly_even_lower

Topic: combinatorics   Node: 3b71468ee6c0

Provenance: helper lemma. Necessary direction of OP-4505. Combines the order-two and order-six exclusions by shortening. See https://discretemath.imp.fu-berlin.de/DMIII-2017/36officers.pdf for the classical order-six obstruction.

If v is a natural number congruent to two modulo four and an index-one orthogonal array of strength three, degree five and order v exists, then v is at least ten.
-/

theorem oa_three_five_singly_even_lower {v : ℕ} (hv : v % 4 = 2)
    (h : has_index_one_oa 3 5 v) : 10 ≤ v := by
  by_contra! hlt
  have : v = 2 ∨ v = 6 := by omega
  rcases this with rfl | rfl
  · exact not_has_index_one_oa_three_five_two h
  · exact not_has_index_one_oa_three_five_six h
