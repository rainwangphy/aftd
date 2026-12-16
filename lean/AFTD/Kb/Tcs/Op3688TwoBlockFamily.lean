import AFTD.Prelude
import AFTD.Kb.Tcs.Op3688AffineMapOfCoeffs

/-!
# op_3688_twoBlockFamily

Topic: combinatorics   Node: b976050b4c33

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The r affine maps L_j(x) = α·Σ_{i<a} x_i + Σ_{k<b} U_{j,k} x_{a+k} − λ on ℝ^{a+b}, as AffineMaps.
-/

/-- The two-block affine family: coefficient α on the first a coordinates, row U j on the last b, offset −λ. -/
noncomputable def op_3688_twoBlockFamily (a b r : ℕ) (α lam : ℤ) (U : Fin r → Fin b → ℤ) : Fin r → AffineMap ℝ (Fin (a + b) → ℝ) ℝ := fun j => op_3688_affineMap_of_coeffs (a + b)
  (fun i : Fin (a + b) => if h : (i : ℕ) < a then (α : ℝ)
    else (U j ⟨(i : ℕ) - a, by have hi := i.isLt; omega⟩ : ℝ))
  (-(lam : ℝ))
