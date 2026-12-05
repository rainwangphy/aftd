import AFTD.Prelude

/-!
# gaussian_binomial

Topic: combinatorics   Node: 9781350f29ca

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 2

The Gaussian binomial coefficient [m choose ℓ]_q as an integer polynomial in q, defined recursively by [m choose 0]_q = 1, [0 choose ℓ+1]_q = 0, and [m+1 choose ℓ+1]_q = [m choose ℓ+1]_q + q^(m-ℓ) * [m choose ℓ]_q.
-/

/-- The Gaussian binomial coefficient [m choose ℓ]_q as a polynomial with integer coefficients. -/
noncomputable def gaussian_binomial (m ℓ : ℕ) : Polynomial ℤ := match m, ℓ with
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, ℓ + 1 => gaussian_binomial m (ℓ + 1) + Polynomial.X ^ (m - ℓ) * gaussian_binomial m ℓ
