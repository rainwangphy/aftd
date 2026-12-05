import AFTD.Prelude

/-!
# partition_product_poly

Topic: combinatorics   Node: 5014b7c56bc6

Provenance: formalization of a published result. Source: arXiv:2612.01900 Eq (1.1)

The partition polynomial B_n(q; b) = ∏_{k=1}^n (1 + (2 + b) q^k + q^(2k)) over a commutative semiring R with parameter b.
-/

/-- Partition polynomial B_n(q; b) = ∏_{k=1}^n (1 + (2 + b) q^k + q^(2k)). -/
noncomputable def partition_product_poly {R : Type*} [CommSemiring R] (n : ℕ) (b : R) : Polynomial R := ∏ k ∈ Finset.Icc 1 n, (1 + Polynomial.C (2 + b) * Polynomial.X ^ k + Polynomial.X ^ (2 * k))
