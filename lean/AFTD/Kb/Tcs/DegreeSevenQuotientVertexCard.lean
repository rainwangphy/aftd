import AFTD.Prelude
import AFTD.Kb.Tcs.DegreeSevenQuotientVertex

/-!
# degree_seven_quotient_vertex_card

Topic: graphs   Node: 7f03a46710c3

Provenance: helper lemma. arXiv:2612.04223 Lemma A.1

The type DegreeSevenQuotientVertex has cardinality 9.
-/

/-- Sanity check: the type DegreeSevenQuotientVertex has exactly 9 elements. -/
theorem degree_seven_quotient_vertex_card : Fintype.card DegreeSevenQuotientVertex = 9 := by
  rfl
