import AFTD.Prelude

/-!
# gammaThreeState

Topic: quantum   Node: 153ec76dccc4

Provenance: formalization of a published result. Source: arXiv:2612.13839, Proposition 3 and Eq. (2)

The catalyst state |Gamma_3> = sqrt((sqrt(3)+1)/(2*sqrt(3))) |0> + sqrt((sqrt(3)-1)/(2*sqrt(3))) |1>.
-/

/-- The single-qubit catalyst state Gamma_3 for exact catalytic rotation by pi/3. -/
noncomputable def gammaThreeState : Fin 2 → ℂ := ![Real.sqrt ((Real.sqrt 3 + 1) / (2 * Real.sqrt 3)),
      Real.sqrt ((Real.sqrt 3 - 1) / (2 * Real.sqrt 3))]
