import AFTD.Prelude
import AFTD.Kb.Physics.CradleUnitMass
import AFTD.Kb.Physics.CradleUnitSpring

/-!
# cradle_unit_b

Topic: classical_mechanics   Node: a810cb76114a

Provenance: helper lemma. step towards perfect_cradle_integer_mass_attained

The Dirichlet-interleaved weight sequence b of the unit-gap cradle: b_{2i+1} = m_i and b_{2i+2} = 1/k_i.
-/

/-- Interleaved mass/compliance sequence b with b(2i+1) = m_i and b(2i+2) = 1/k_i. -/
noncomputable def cradle_unit_b (n s : ℕ) : ℝ := if s % 2 = 1 then (cradle_unit_mass n (s / 2) : ℝ)
  else (cradle_unit_spring n (s / 2 - 1))⁻¹
