import AFTD.Prelude

/-!
# bonsai_omission_integral

Topic: combinatorics   Node: 517f5f5659a1

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for the uniform high hook window when branch orders are bounded. Experiments 66613 and 66649.

For a polynomial p in Y over rational polynomials in t, sum its Y coefficients of index i below n divided by n−i. The output is a rational polynomial in t.
-/

noncomputable def bonsai_omission_integral (n : ℕ) (p : Polynomial (Polynomial ℚ)) :
    Polynomial ℚ :=
  ∑ i ∈ Finset.range n, p.coeff i * Polynomial.C (((n:ℚ) - i)⁻¹)
