import AFTD.Prelude
import AFTD.Kb.Tcs.Op3688Slices

/-!
# op_3688_slicingNumber

Topic: combinatorics   Node: 87993b4db89a

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

S(n), the minimum number of affine hyperplanes slicing every edge of {-1,1}ⁿ, defined as the sInf of the set of sizes of slicing families.
-/

/-- The slicing number S(n) in terms of op_3688_slices. -/
noncomputable def op_3688_slicingNumber (n : ℕ) : ℕ := sInf {m : ℕ | ∃ L : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ, op_3688_slices n m L}
