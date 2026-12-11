import AFTD.Prelude

/-!
# catalyticCircuitW

Topic: quantum   Node: 9aa7c5ee2362

Provenance: formalization of a published result. Source: arXiv:2612.13839, Eq. (2) and Proposition 3

The two-qubit catalytic circuit W = (Z tensor I) CY (I tensor U) CY where U = T H T, using two T gates, two controlled-Y gates, one Hadamard gate, and one Z gate.
-/

/-- The two-qubit catalytic circuit W = (Z tensor I) CY (I tensor U) CY where U = T H T. -/
noncomputable def catalyticCircuitW : Matrix (Fin 4) (Fin 4) ℂ :=
  let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.exp (Complex.I * (Real.pi / 4))]
  let U : Matrix (Fin 2) (Fin 2) ℂ := T * H * T
  let CY : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0]
  let IU : Matrix (Fin 4) (Fin 4) ℂ := !![U 0 0, U 0 1, 0, 0; U 1 0, U 1 1, 0, 0; 0, 0, U 0 0, U 0 1; 0, 0, U 1 0, U 1 1]
  let ZI : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  ZI * CY * IU * CY
