import AFTD.Prelude

/-!
# canonical_caterpillar_candidate_formula

Topic: graphs   Node: 6add65ffab53

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 5.1, Proposition 5.1

For three natural numbers n, Δ, and D, `canonical_caterpillar_candidate_formula n Δ D : ℚ` computes the rational candidate value for the inverse connective eccentricity index of the canonical caterpillar C_{n,Δ,D}. It defines natural numbers `c = Δ - 2`, `K = n - D - 1`, `q = K / c`, and `r = K % c`, the rational value `path_val : ℚ = (3 * (D : ℚ)^2 + 12 * (D : ℚ) + ((D % 2 : ℕ) : ℚ)) / 8`, the increment function `A (k : ℕ) : ℚ = (k : ℚ) + 1 / ((k : ℚ) + 2) - 1 / 2`, and computes the rational value `path_val + (K : ℚ) + A c * ((q * D : ℕ) - (((q + 1)^2 / 4 : ℕ) : ℚ)) + A r * ((D : ℚ) - (((q + 2) / 2 : ℕ) : ℚ))`, where `(q + 1)^2 / 4` and `(q + 2) / 2` are evaluated using natural number floor division in `ℕ` before being coerced to `ℚ`.
-/

/-- The rational-valued candidate evaluation of the inverse connective eccentricity index of a canonical caterpillar. -/
def canonical_caterpillar_candidate_formula (n Δ D : ℕ) : ℚ :=
  let c := Δ - 2
  let K := n - D - 1
  let q := K / c
  let r := K % c
  let path_val : ℚ := (3 * (D : ℚ)^2 + 12 * (D : ℚ) + ((D % 2 : ℕ) : ℚ)) / 8
  let A (k : ℕ) : ℚ := (k : ℚ) + 1 / ((k : ℚ) + 2) - 1 / 2
  path_val + (K : ℚ) +
    A c * ((q * D : ℕ) - (((q + 1)^2 / 4 : ℕ) : ℚ)) +
    A r * ((D : ℚ) - (((q + 2) / 2 : ℕ) : ℚ))
