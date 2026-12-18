import AFTD.Prelude

/-!
# complex_projective_fisher_number

Topic: combinatorics   Node: 2ee2a3b8eea0

Provenance: formalization of a published result. Source: A. J. Scott, Tight informationally complete quantum measurements, https://arxiv.org/pdf/quant-ph/0604049, equation (4), right side of the complex projective design bound.

For natural d,q let m=floor(q/2). Return binomial(d+m−1,m) times binomial(d+(q−m)−1,q−m). All subtractions are truncated natural subtraction.
-/

def complex_projective_fisher_number (d q : ℕ) : ℕ :=
  let m := q / 2
  Nat.choose (d + m - 1) m * Nat.choose (d + (q-m) - 1) (q-m)
