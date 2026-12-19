import AFTD.Prelude

/-!
# truncated_column_series

Topic: combinatorics   Node: 09f3cfb28e37

Provenance: formalization of a published result. Source: arXiv:2612.28218 Sec. 6

For an integer L ≥ 1, the truncated column generating function C_L(x) is defined in ℚ⟦X⟧ by the product ∏_{d=1}^L (1 - (-1)^{d-1} X^d)⁻¹.
-/

/-- The truncated column generating function C_L(x) = ∏_{d=1}^L (1 - (-1)^{d-1} x^d)⁻¹ in ℚ⟦X⟧. -/
noncomputable def truncated_column_series (L : ℕ) : PowerSeries ℚ := ∏ d ∈ Finset.Icc 1 L, (1 - PowerSeries.C ((-1 : ℚ) ^ (d - 1)) * PowerSeries.X ^ d)⁻¹
