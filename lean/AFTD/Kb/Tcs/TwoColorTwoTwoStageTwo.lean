import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorTwoTwoCore
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_two_two_stage_two

Topic: combinatorics   Node: 4725751da968

Provenance: helper lemma. step towards two_color_signed_positivity_k_two_m_two

The subfamily of the r-th slice of C(2, 2, n) with blue partition the r+2 copies of 1 and every green part in {1, 2r + 2, 2r + 3}.
-/

open scoped Classical in
/-- Second intermediate subfamily of the r-th slice: blue is 1^(r+2) and green parts are among 1, 2r+2, 2r+3. -/
def two_color_two_two_stage_two (n r : ℕ) : Finset (TwoColorPartition n) := (two_color_two_two_core n r).filter
    (fun π => π.blue.parts = Multiset.replicate (r + 2) 1 ∧
      ∀ x ∈ π.green.parts, x = 1 ∨ x = 2 * r + 2 ∨ x = 2 * r + 3)
