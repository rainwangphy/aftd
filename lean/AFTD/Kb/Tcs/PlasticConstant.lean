import AFTD.Prelude

/-!
# plastic_constant

Topic: information   Node: b543b23dedb0

Provenance: formalization of a published result. Source: arXiv:2612.27233, Eq. (9)

The plastic constant rho is defined by ((9 + Real.sqrt 69) / 18)^(1/3) + ((9 - Real.sqrt 69) / 18)^(1/3).
-/

/-- The plastic constant rho, the unique real root of x^3 - x - 1 = 0. -/
noncomputable def plastic_constant : ℝ := ((9 + Real.sqrt 69) / 18) ^ (1 / 3 : ℝ) + ((9 - Real.sqrt 69) / 18) ^ (1 / 3 : ℝ)
