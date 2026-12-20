import AFTD.Prelude
import AFTD.Kb.NumberTheory.CrossNumber
import AFTD.Kb.Tcs.IsRegularSequenceZero

/-!
# cross_number_zero

Topic: elementary_number_theory   Node: 6ed73d4f507b

Provenance: helper lemma. folklore

The cross number of the empty multiset is zero.
-/

/-- The cross number of the empty multiset is 0. -/
theorem cross_number_zero {G : Type*} [AddCommGroup G] : cross_number (0 : Multiset G) = 0 := by first | exact is_regular_sequence_zero | (apply is_regular_sequence_zero <;> assumption) | (apply is_regular_sequence_zero <;> simp_all) | simpa using is_regular_sequence_zero | (simp only [cross_number] at *; first | exact is_regular_sequence_zero | (apply is_regular_sequence_zero <;> assumption) | (apply is_regular_sequence_zero <;> simp_all) | simpa using is_regular_sequence_zero)
