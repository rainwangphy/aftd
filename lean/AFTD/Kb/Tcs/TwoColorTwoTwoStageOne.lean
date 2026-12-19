import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorTwoTwoCore
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_two_two_stage_one

Topic: combinatorics   Node: 89b7ee37663d

Provenance: helper lemma. step towards two_color_signed_positivity_k_two_m_two

The subfamily of the r-th slice of C(2, 2, n) in which the blue partition contains a part 1 and every green part is at most 2r + 3.
-/

open scoped Classical in
/-- First intermediate subfamily of the r-th slice of C(2,2,n): smallest part 1 in blue and all green parts bounded by 2r+3. -/
def two_color_two_two_stage_one (n r : ℕ) : Finset (TwoColorPartition n) := (two_color_two_two_core n r).filter
    (fun π => (1 : ℕ) ∈ π.blue.parts ∧ ∀ x ∈ π.green.parts, x ≤ 2 * r + 3)
