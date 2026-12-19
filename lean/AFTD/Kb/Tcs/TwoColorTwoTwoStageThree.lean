import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorTwoTwoCore
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_two_two_stage_three

Topic: combinatorics   Node: 1a89b5fdfcc7

Provenance: helper lemma. step towards two_color_signed_positivity_k_two_m_two

The subfamily of the r-th slice of C(2, 2, n) with blue partition the r+2 copies of 1, every green part equal to 1 or 2r + 3, and at most 2r + 1 green copies of 1.
-/

open scoped Classical in
/-- Third intermediate subfamily of the r-th slice: blue is 1^(r+2), green parts are 1's and 2r+3's, and at most 2r+1 ones occur in green. -/
def two_color_two_two_stage_three (n r : ℕ) : Finset (TwoColorPartition n) := (two_color_two_two_core n r).filter
    (fun π => π.blue.parts = Multiset.replicate (r + 2) 1 ∧
      (∀ x ∈ π.green.parts, x = 1 ∨ x = 2 * r + 3) ∧
      Multiset.count 1 π.green.parts ≤ 2 * r + 1)
