import AFTD.Prelude

/-!
# f2_poly_space

Topic: combinatorics   Node: 4ecd5dc07bd8

Provenance: formalization of a published result. Source: arXiv:2612.27199, Section 2

For any integer k and dimension n, the subspace P_{<= k}(F_2^n) of functions from F_2^n to F_2 represented by multilinear polynomials of degree at most k, spanned by monomials prod_{i in S} x_i with |S| <= k, and equal to {0} when k < 0.
-/

/-- Subspace of multilinear polynomials of degree at most k on Fin n -> ZMod 2, defined as zero when k < 0. -/
def f2_poly_space (n : ℕ) (k : ℤ) : Submodule (ZMod 2) ((Fin n → ZMod 2) → ZMod 2) := Submodule.span (ZMod 2) { f | ∃ (S : Finset (Fin n)), (S.card : ℤ) ≤ k ∧ f = fun x => ∏ i ∈ S, x i }
