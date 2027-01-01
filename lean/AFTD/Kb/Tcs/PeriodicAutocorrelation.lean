import AFTD.Prelude

/-!
# periodic_autocorrelation

Topic: combinatorics   Node: 19c803e86ff9

Provenance: formalization of a published result. Source: scout/2612-48612-exact-book-ramsey-numbers-from-two-block-constructions-and.md:235

The periodic autocorrelation C_F(j) of a sequence F : ZMod m → ℤ is the sum over all i ∈ ZMod m of F(i) * F(i + j).
-/

/-- The periodic autocorrelation of a sequence F on ZMod m at shift j. -/
def periodic_autocorrelation (m : ℕ) [NeZero m] (F : ZMod m → ℤ) (j : ZMod m) : ℤ := ∑ i : ZMod m, F i * F (i + j)
