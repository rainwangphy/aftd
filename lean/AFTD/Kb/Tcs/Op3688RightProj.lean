import AFTD.Prelude

/-!
# op_3688_rightProj

Topic: combinatorics   Node: d05ace6a4ca6

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The projection ℝ^{a+b} → ℝ^b dropping the first a coordinates.
-/

/-- Coordinate projection from ℝ^{a+b} onto the last b coordinates, as an affine map. -/
noncomputable def op_3688_rightProj (a b : ℕ) : (Fin (a + b) → ℝ) →ᵃ[ℝ] (Fin b → ℝ) := (LinearMap.pi (fun k : Fin b =>
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + b) => ℝ) (Fin.natAdd a k))).toAffineMap
