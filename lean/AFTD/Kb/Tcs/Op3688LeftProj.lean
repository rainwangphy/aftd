import AFTD.Prelude

/-!
# op_3688_leftProj

Topic: combinatorics   Node: 9d6304613ee9

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The projection ℝ^{a+b} → ℝ^a dropping the last b coordinates.
-/

/-- Coordinate projection from ℝ^{a+b} onto the first a coordinates, as an affine map. -/
noncomputable def op_3688_leftProj (a b : ℕ) : (Fin (a + b) → ℝ) →ᵃ[ℝ] (Fin a → ℝ) := (LinearMap.pi (fun k : Fin a =>
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + b) => ℝ) (Fin.castLE (Nat.le_add_right a b) k))).toAffineMap
