import AFTD.Prelude

/-!
# winkler_bound

Topic: combinatorics   Node: db6bb94b01e4

Provenance: formalization of a published result. Source: arXiv:2612.11309 Thm. 3

Winkler's lower bound ⌈n(2n - 1) / 3⌉ on the minimal number of adjacent transpositions needed to reverse n piles of two cards.
-/

/-- Winkler's lower bound ceil(n * (2 * n - 1) / 3) on the minimal number of transpositions. -/
def winkler_bound (n : ℕ) : ℕ := (n * (2 * n - 1) + 2) / 3
