import AFTD.Prelude

/-!
# complete_irregulator_feasible

Topic: graphs   Node: bb44f88e8476

Provenance: formalization of a published result. Source: arXiv:2612.33060, Section 2, equations (4) and (5). Expand the square with h=t+D and split off the first two coordinates.

For natural numbers t, D and q, weight q is feasible if there are natural numbers x, y, N and a sequence u of natural numbers with q = x + 2y + ∑_{0 ≤ j < N} (j+3)u(j) and tD + q + x² + y² + ∑_{0 ≤ j < N} u(j)² ≤ 2t(x+y+∑_{0 ≤ j < N} u(j)) + (x+y+∑_{0 ≤ j < N} u(j))². The first two entries are x and y and the remaining finite tail starts at weight three.
-/

def complete_irregulator_feasible (t D q : ℕ) : Prop :=
  ∃ x y N : ℕ, ∃ u : ℕ → ℕ,
    q = x + 2 * y + ∑ j ∈ Finset.range N, (j + 3) * u j ∧
    t * D + q + x ^ 2 + y ^ 2 + (∑ j ∈ Finset.range N, u j ^ 2) ≤
      2 * t * (x + y + ∑ j ∈ Finset.range N, u j) +
        (x + y + ∑ j ∈ Finset.range N, u j) ^ 2
