import AFTD.Prelude
import AFTD.Kb.Tcs.BurningNumber
import AFTD.Kb.Tcs.QBurningNumberUnit

/-!
# burning_number_unit

Topic: graphs   Node: bbef46a2dff3

Provenance: helper lemma. arXiv:1509.05376

For any simple graph G on the single-vertex type Unit, the burning number burning_number G is equal to 1.
-/

/-- The burning number of any graph on the single-vertex type Unit is 1. -/
theorem burning_number_unit (G : SimpleGraph Unit) : burning_number G = 1 := by first | exact q_burning_number_unit | (apply q_burning_number_unit <;> assumption) | (apply q_burning_number_unit <;> simp_all) | simpa using q_burning_number_unit | (simp only [burning_number] at *; first | exact q_burning_number_unit | (apply q_burning_number_unit <;> assumption) | (apply q_burning_number_unit <;> simp_all) | simpa using q_burning_number_unit)
