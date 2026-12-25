import AFTD.Prelude
import AFTD.Kb.Tcs.FMinus43
import AFTD.Kb.Tcs.StandardCoreTwoOneCard

/-!
# f_minus_4_3_card

Topic: graphs   Node: bf769db9d4ec

Provenance: helper lemma. arXiv:2612.38727 Lemma 2.2

The hypergraph f_minus_4_3 has exactly 12 edges.
-/

/-- f_minus_4_3 has exactly 12 edges. -/
theorem f_minus_4_3_card : f_minus_4_3.card = 12 := by first | exact standard_core_two_one_card | (apply standard_core_two_one_card <;> assumption) | (apply standard_core_two_one_card <;> simp_all) | simpa using standard_core_two_one_card | (simp only [f_minus_4_3] at *; first | exact standard_core_two_one_card | (apply standard_core_two_one_card <;> assumption) | (apply standard_core_two_one_card <;> simp_all) | simpa using standard_core_two_one_card)
