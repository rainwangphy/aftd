import AFTD.Prelude
import AFTD.Kb.Tcs.OddCoveringDelta

/-!
# odd_covering_j0

Topic: information   Node: fc515c55f87c

Provenance: formalization of a published result. Source: arXiv:2612.49172 Cor. 11

For alphabet size q and length n, j0 is the smallest index j in {0, ..., n} such that |L - q*j| attains the minimum value delta.
-/

/-- The smallest index j0 in {0, ..., n} minimizing |L - q*j|. -/
def odd_covering_j0 (q n : ℕ) : ℕ :=
  let L : ℤ := 1 + n * (q - 1)
  let δ := odd_covering_delta q n
  ((List.range (n + 1)).filter (fun (j : ℕ) => (L - (q : ℤ) * (j : ℤ)).natAbs = δ)).headD 0
