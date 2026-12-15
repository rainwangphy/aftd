import AFTD.Prelude

/-!
# ghost_bound

Topic: combinatorics   Node: 5f3146048818

Provenance: formalization of a published result. Source: arXiv:2612.18349, Theorem 1.1

The function ghost_bound : ℕ → ℕ maps each natural number n to a natural number as follows: letting h = n / 2, it returns 3 * h ^ 2 - h if n is even, and 3 * h ^ 2 + 3 * h + 1 if n is odd.
-/

/-- Sharp upper bound F(n) on candidate locations for three bearing-only receivers observing n targets. -/
def ghost_bound (n : ℕ) : ℕ :=
  let h := n / 2
  if Even n then 3 * h ^ 2 - h else 3 * h ^ 2 + 3 * h + 1
