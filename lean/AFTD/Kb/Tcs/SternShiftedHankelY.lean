import AFTD.Prelude
import AFTD.Kb.Tcs.SternShiftedHankel

/-!
# sternShiftedHankelY

Topic: combinatorics   Node: 60c740326b78

Provenance: formalization of a published result. Source: scout/2612-26228-nonvanishing-of-the-hankel-determinants-of-stern-s-diatomic.md:1160

The normalized shifted Hankel determinant Y_k at index k is the integer quotient H_{4k+1} / 2^(4k).
-/

/-- Normalized shifted Hankel determinant Y_k = H_{4k+1} / 2^{4k}. -/
def sternShiftedHankelY (k : ℕ) : ℤ := sternShiftedHankel (4 * k + 1) / (2 ^ (4 * k) : ℤ)
