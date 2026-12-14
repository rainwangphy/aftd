import AFTD.Prelude

/-!
# two_weakly_compatible_triple_bound

Topic: combinatorics   Node: 523933f2d071

Provenance: formalization of a published result. Source: OP-3552; arXiv:2612.01710

The benchmark bound B(n) = n(n - 3)/2 for the maximum size of a 2-weakly compatible triple system on n labels.
-/

/-- The benchmark bound B(n) = n(n-3)/2 for 2-weakly compatible triple systems. -/
def two_weakly_compatible_triple_bound (n : ℕ) : ℕ := n * (n - 3) / 2
