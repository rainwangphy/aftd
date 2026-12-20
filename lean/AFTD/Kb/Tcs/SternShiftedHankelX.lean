import AFTD.Prelude
import AFTD.Kb.Tcs.SternShiftedHankel

/-!
# sternShiftedHankelX

Topic: combinatorics   Node: 16c72d185cf6

Provenance: formalization of a published result. Source: scout/2612-26228-nonvanishing-of-the-hankel-determinants-of-stern-s-diatomic.md:1160

The normalized shifted Hankel determinant X_k at index k is the integer quotient H_{4k} / 2^(4k-1).
-/

/-- Normalized shifted Hankel determinant X_k = H_{4k} / 2^{4k-1}. -/
def sternShiftedHankelX (k : ℕ) : ℤ := sternShiftedHankel (4 * k) / (2 ^ (4 * k - 1) : ℤ)
