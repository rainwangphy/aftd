import AFTD.Prelude

/-!
# perfect_cradle_limiting_dispersion

Topic: classical_mechanics   Node: 0c1707dfac21

Provenance: formalization of a published result. Source: knowledgebase, OP-3735

For any natural number D, perfect_cradle_limiting_dispersion D is defined as the real number 2 * Real.log a + Real.log (A ^ 2 - 1) - 2 + A * Real.log ((A + 1) / (A - 1)), where a = Real.pi / (2 * (D : ℝ)) and A = 1 / Real.sin a.
-/

/-- Conjectured thermodynamic dispersion limit 2 log a + log(A^2 - 1) - 2 + A log((A+1)/(A-1)) for fixed natural number D. -/
noncomputable def perfect_cradle_limiting_dispersion (D : ℕ) : ℝ := let a := Real.pi / (2 * (D : ℝ))
  let A := 1 / Real.sin a
  2 * Real.log a + Real.log (A ^ 2 - 1) - 2 + A * Real.log ((A + 1) / (A - 1))
