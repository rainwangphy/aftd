import AFTD.Prelude

/-!
# f2_poly_space_prod

Topic: combinatorics   Node: 09cb57ea28af

Provenance: formalization of a published result. Source: arXiv:2612.27199, Section 2 and Section 3

For any integer k and dimension n, the subspace P_{<= k}(F_2^n x F_2^n) of functions from F_2^n x F_2^n to F_2 represented by multilinear polynomials of total degree at most k, spanned by monomials (prod_{i in I} x_i)(prod_{j in J} y_j) with |I| + |J| <= k, and equal to {0} when k < 0.
-/

/-- Subspace of multilinear polynomials of degree at most k on (Fin n -> ZMod 2) x (Fin n -> ZMod 2), defined as zero when k < 0. -/
def f2_poly_space_prod (n : ℕ) (k : ℤ) : Submodule (ZMod 2) (((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ZMod 2) := Submodule.span (ZMod 2) { f | ∃ (I J : Finset (Fin n)), (I.card : ℤ) + (J.card : ℤ) ≤ k ∧ f = fun (x, y) => (∏ i ∈ I, x i) * (∏ j ∈ J, y j) }
