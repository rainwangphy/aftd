import AFTD.Prelude

/-!
# five_product_term_bound_w

Topic: algebraic_complexity   Node: 318c99923899

Provenance: formalization of a published result. Source: arXiv:2612.07975 Lemma 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The bound $W_{\geq m} = \sum_{\ell=m}^M \binom{M}{\ell} 4^\ell$ on the number of surviving terms.
-/

/-- The bound W_{>= m} = sum_{ell=m}^M (M choose ell) * 4^ell on the number of surviving terms. -/
def five_product_term_bound_w (M m : ℕ) : ℕ :=
  ∑ ell ∈ Finset.Icc m M, Nat.choose M ell * 4 ^ ell
