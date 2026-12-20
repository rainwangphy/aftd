import AFTD.Prelude

/-!
# sternHankelPairWeight

Topic: combinatorics   Node: b9f30d648d72

Provenance: formalization of a published result. Source: scout/2612-26228-nonvanishing-of-the-hankel-determinants-of-stern-s-diatomic.md:1160

The asymptotic weight w(a, b) of an integer residue pair (a, b) is 2 if both a and b are odd, 4 if both a and b are even and a + b ≡ 2 mod 4, and 0 otherwise.
-/

/-- The 2-adic joint distribution weight w(a,b) for the normalized shifted Hankel pair. -/
def sternHankelPairWeight (a b : ℤ) : ℕ := if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then 2
  else if a % 2 = 0 ∧ b % 2 = 0 ∧ (a + b) % 4 = 2 then 4
  else 0
