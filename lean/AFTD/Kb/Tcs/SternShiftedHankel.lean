import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix

/-!
# sternShiftedHankel

Topic: combinatorics   Node: ffa9e9cef5f6

Provenance: formalization of a published result. Source: scout/2612-26228-nonvanishing-of-the-hankel-determinants-of-stern-s-diatomic.md:1160

The shifted Hankel determinant H_n of order n of Stern's diatomic sequence is the determinant of the n by n integer matrix with entries s(i+j+1) for 0 ≤ i, j < n, where s is Stern's diatomic sequence.
-/

/-- Shifted Hankel determinant H_n = det(s(i+j+1))_{0 ≤ i, j < n} of Stern's diatomic sequence. -/
def sternShiftedHankel (n : ℕ) : ℤ := (LUMoment.hankel (fun j => (sternDiatomic j : ℤ)) 1 n).det
