import AFTD.Prelude

/-!
# op_3688_affineMap_of_coeffs

Topic: combinatorics   Node: 52fd87db93bc

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The affine form x ↦ Σ_i a_i x_i + c as an AffineMap.
-/

/-- Builds the affine form with coefficient vector a and constant c. -/
noncomputable def op_3688_affineMap_of_coeffs (n : ℕ) (a : Fin n → ℝ) (c : ℝ) : AffineMap ℝ (Fin n → ℝ) ℝ := (∑ i : Fin n, a i • LinearMap.proj i).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) c
