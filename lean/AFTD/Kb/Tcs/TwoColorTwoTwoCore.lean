import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorCSet
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_two_two_core

Topic: combinatorics   Node: b5674ce45f76

Provenance: helper lemma. step towards two_color_signed_positivity_k_two_m_two

The slice of C(2, 2, n) consisting of the partitions having exactly r + 2 blue parts.
-/

open scoped Classical in
/-- The r-th slice of two_color_c_set 2 2 n: the partitions with r + 2 blue parts. -/
def two_color_two_two_core (n r : ℕ) : Finset (TwoColorPartition n) := (two_color_c_set 2 2 n).filter (fun π => π.blue.parts.card = r + 2)
