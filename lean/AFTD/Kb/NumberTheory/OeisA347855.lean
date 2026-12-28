import AFTD.Prelude

/-!
# oeis_a347855

Topic: elementary_number_theory   Node: 8ff8baf71c10

Provenance: formalization of a published result. Source: arXiv:2612.38078 Eq. (30)

The rational sequence oeis_a347855, mapping each natural number n to the rational number (3^n * (4n)!) / ((2n)! * n! * ∏_{k=1}^n (n + 3k)), where the product is taken over all natural numbers k in Finset.Icc 1 n.
-/

/-- The gamma-ratio sequence OEIS A347855 as a rational number. -/
def oeis_a347855 (n : ℕ) : ℚ := (3 ^ n * (4 * n).factorial : ℚ) /
    ((2 * n).factorial * n.factorial * ∏ k ∈ Finset.Icc 1 n, (n + 3 * k))
