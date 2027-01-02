import AFTD.Prelude

/-!
# odd_covering_delta

Topic: information   Node: f733e5708996

Provenance: formalization of a published result. Source: arXiv:2612.49172 Eq. (1)

For alphabet size q and block length n with sphere size L = 1 + n(q - 1), delta is the minimum of |L - q*j| over integers j from 0 to n.
-/

/-- The minimum absolute eigenvalue delta = min_{0 <= j <= n} |L - q*j| of the adjacency matrix. -/
def odd_covering_delta (q n : ℕ) : ℕ :=
  let L : ℤ := 1 + n * (q - 1)
  ((List.range (n + 1)).map (fun (j : ℕ) => (L - (q : ℤ) * (j : ℤ)).natAbs)).foldl min (1 + n * (q - 1))
