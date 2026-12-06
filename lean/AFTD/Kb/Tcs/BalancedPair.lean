import AFTD.Prelude

/-!
# balanced_pair

Topic: combinatorics   Node: 61229b00686f

Provenance: formalization of a published result. Source: arXiv:2612.00469 eq. (2.3) / Section 3

The balanced-pair convexity minimum bp(T, P) for non-negative integers summing to T across P parts, defined by b * choose(q+1, 2) + (P - b) * choose(q, 2) where T = P * q + b and 0 ≤ b < P.
-/

/-- The balanced-pair convexity minimum bp(T, P) for non-negative integers summing to T across P parts. -/
def balanced_pair (T P : ℕ) : ℕ := (T % P) * Nat.choose (T / P + 1) 2 + (P - T % P) * Nat.choose (T / P) 2
