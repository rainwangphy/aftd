import AFTD.Prelude

/-!
# op_3688_soifferU

Topic: combinatorics   Node: 1c5fe59c214b

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The 8×4 integer matrix of Soiffer et al. (arXiv:2602.16807), rows (2,6,−16,−2), (−2,−6,16,2), (−2,16,6,−2), (2,−16,−6,2), (8,−2,2,−14), (−8,2,−2,14), (−14,−2,−2,−8), (14,2,2,8), giving 8 planes slicing Q₁₀.
-/

/-- The 8×4 block of the Soiffer-Q10 construction (with a = 6, α = −4, λ = 1). -/
def op_3688_soifferU : Fin 8 → Fin 4 → ℤ := ![![ 2,  6,-16, -2],
  ![-2, -6, 16,  2],
  ![-2, 16,  6, -2],
  ![ 2,-16, -6,  2],
  ![ 8, -2,  2,-14],
  ![-8,  2, -2, 14],
  ![-14,-2, -2, -8],
  ![ 14, 2,  2,  8]]
