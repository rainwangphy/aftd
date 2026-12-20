import AFTD.Prelude
import AFTD.Kb.NumberTheory.CrossNumber
import AFTD.Kb.NumberTheory.CrossNumberZero

/-!
# cross_number_singleton_zero

Topic: elementary_number_theory   Node: 05b7d3c99b82

Provenance: helper lemma. folklore

The cross number of the singleton multiset containing only the zero element is 1.
-/

/-- The cross number of the singleton multiset containing only 0 is 1. -/
theorem cross_number_singleton_zero {G : Type*} [AddCommGroup G] : cross_number ({0} : Multiset G) = 1 := by first | exact cross_number_zero | (apply cross_number_zero <;> assumption) | (apply cross_number_zero <;> simp_all) | simpa using cross_number_zero | (simp only [cross_number] at *; first | exact cross_number_zero | (apply cross_number_zero <;> assumption) | (apply cross_number_zero <;> simp_all) | simpa using cross_number_zero)
