import AFTD.Prelude

/-!
# op4025_B_series

Topic: combinatorics   Node: bc4597a89ccb

Provenance: helper lemma. step towards op4025_consecutive_coeff_diff_bound

For odd L, the nonnegative-coefficient quotient B_L(X) = ∏_{odd d, 3 ≤ d ≤ L} (1 + X^d) · ∏_{even e, L < e ≤ 2L} (1 - X^e)^{-1}, the series satisfying C_L = (1+X)·B_L.
-/

/-- The quotient series B_L = ∏_{odd 3≤d≤L}(1 + X^d) · ∏_{even L<e≤2L}(1 - X^e)⁻¹, so that C_L = (1+X)·B_L for odd L ≥ 1. -/
noncomputable def op4025_B_series (L : ℕ) : PowerSeries ℚ := (∏ d ∈ (Finset.Icc 3 L).filter (fun d => Odd d), (1 + PowerSeries.X ^ d)) *
    ∏ e ∈ (Finset.Icc (L + 1) (2 * L)).filter (fun e => Even e), (1 - PowerSeries.X ^ e)⁻¹
