import AFTD.Prelude

/-!
# binomid_coeff

Topic: elementary_number_theory   Node: d360f83ce564

Provenance: formalization of a published result. Source: arXiv:2612.32680, Section 1

For a polynomial T over the rationals and nonnegative integers i and j, the binomid coefficient D_T(i, j) is the product of T(k) for k from 1 to i+j divided by the product of (the product of T(k) for k from 1 to i) and (the product of T(k) for k from 1 to j).
-/

/-- The generalized binomial coefficient D_T(i, j) formed from products of polynomial values. -/
noncomputable def binomid_coeff (T : Polynomial ℚ) (i j : ℕ) : ℚ :=
  (∏ k ∈ Finset.Icc 1 (i + j), T.eval (k : ℚ)) /
    ((∏ k ∈ Finset.Icc 1 i, T.eval (k : ℚ)) * (∏ k ∈ Finset.Icc 1 j, T.eval (k : ℚ)))
