import AFTD.Prelude
import AFTD.Kb.Physics.CradleUnitMass

/-!
# cradle_unit_spring

Topic: classical_mechanics   Node: 3145ac370130

Provenance: helper lemma. step towards perfect_cradle_integer_mass_attained

The spring constant k_i = m_i·(2i+1)·(n−i)/2 of the dispersionless (unit-gap) cradle.
-/

/-- Spring constant of the unit-gap cradle at bond i. -/
noncomputable def cradle_unit_spring (n i : ℕ) : ℝ := (cradle_unit_mass n i : ℝ) * (2 * (i : ℝ) + 1) * ((n : ℝ) - (i : ℝ)) / 2
