import AFTD.Prelude
import AFTD.Kb.Tcs.CoverageStatus
import AFTD.Kb.Tcs.IsStatusRow

/-!
# is_status_row_c

Topic: online_algorithms   Node: 74e345b7ad95

Provenance: helper lemma. arXiv:2612.35875, Section 4

The singleton list consisting of a single covered column is a valid status row.
-/

/-- The single covered column [C] is a valid status row. -/
theorem is_status_row_c : IsStatusRow [CoverageStatus.C] := by
  intro i hi
  simp only [List.length_singleton] at hi
  have : i = 0 := by omega
  subst this
  simp
