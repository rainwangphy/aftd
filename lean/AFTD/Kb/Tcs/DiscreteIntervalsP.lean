import AFTD.Prelude

/-!
# discrete_intervals_p

Topic: learning   Node: 29cabc0d2991

Provenance: formalization of a published result. Source: arXiv:2611.28727, eq. (1)

The sequence discrete_intervals_p : ℕ → ℕ, defined by discrete_intervals_p 0 = 1, discrete_intervals_p 1 = 2, discrete_intervals_p 2 = 3, and for d ≥ 3, discrete_intervals_p d = if d % 2 = 1 then 5 * 2^((d - 1) / 2 - 1) else 7 * 2^(d / 2 - 2).
-/

/-- The threshold sequence P(d) governing the Littlestone dimension of discrete intervals. -/
def discrete_intervals_p : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | d => if d % 2 = 1 then 5 * 2 ^ ((d - 1) / 2 - 1) else 7 * 2 ^ (d / 2 - 2)
