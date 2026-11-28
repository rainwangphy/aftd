import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Quaternary0331012MisereOutcome
import AFTD.Kb.GameTheoryEconomics.MisereOutcome
import AFTD.Kb.GameTheoryEconomics.Quaternary03102MisereOutcomeZeroZero

/-!
# quaternary_0331012_misere_outcome_zero_zero

Topic: combinatorial_games   Node: 82852fe30e33

Provenance: helper lemma. arXiv:2611.29198, Section 2.1

In the quaternary game 0.331012, the empty position (0, 0) has misère outcome N.
-/

/-- The empty position (0, 0) in 0.331012 has misère outcome N. -/
theorem quaternary_0331012_misere_outcome_zero_zero : quaternary_0331012_misere_outcome 0 0 = MisereOutcome.N := by first | exact quaternary_03102_misere_outcome_zero_zero | (apply quaternary_03102_misere_outcome_zero_zero <;> assumption) | (apply quaternary_03102_misere_outcome_zero_zero <;> simp_all) | simpa using quaternary_03102_misere_outcome_zero_zero | (simp only [MisereOutcome, quaternary_0331012_misere_outcome] at *; first | exact quaternary_03102_misere_outcome_zero_zero | (apply quaternary_03102_misere_outcome_zero_zero <;> assumption) | (apply quaternary_03102_misere_outcome_zero_zero <;> simp_all) | simpa using quaternary_03102_misere_outcome_zero_zero)
