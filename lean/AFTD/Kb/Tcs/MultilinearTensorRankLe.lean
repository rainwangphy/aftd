import AFTD.Prelude

/-!
# multilinear_tensor_rank_le

Topic: algebraic_complexity   Node: 776f3bacadec

Provenance: formalization of a published result. Source: arXiv:2612.14642 Section 1, 'The Tensor Rank of the n x n Determinant over F2 is 2^n - n'

A multilinear form T on n row vectors of length n over a commutative ring R has tensor rank at most r if T can be expressed as a sum of r rank-1 multilinear forms, each given by the product of n linear forms on the rows.
-/

/-- A multilinear form on n rows has tensor rank at most r if it can be written as a sum of r rank-1 multilinear forms. -/
def multilinear_tensor_rank_le {n : ℕ} {R : Type*} [CommRing R]
    (T : MultilinearMap R (fun _ : Fin n => Fin n → R) R) (r : ℕ) : Prop :=
  ∃ ℓ : Fin r → Fin n → (Fin n → R) →ₗ[R] R,
    T = ∑ k : Fin r, (MultilinearMap.mkPiAlgebra R (Fin n) R).compLinearMap (ℓ k)
