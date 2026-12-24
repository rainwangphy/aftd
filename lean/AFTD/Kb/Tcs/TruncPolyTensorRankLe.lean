import AFTD.Prelude

/-!
# trunc_poly_tensor_rank_le

Topic: algebraic_complexity   Node: 6675f19d7829

Provenance: formalization of a published result. Source: arXiv:2612.34217 Section II

For a semiring R and natural numbers n and r, trunc_poly_tensor_rank_le R n r is the proposition that there exist matrices U, V, W of dimension r by n over R such that for all i, j, k in Fin n, the sum over t in Fin r of W t k * U t i * V t j equals 1 if (i : ℕ) + (j : ℕ) = (k : ℕ) and 0 otherwise.
-/

/-- The bilinear complexity (tensor rank) of truncated polynomial multiplication modulo x^n over R is at most r. -/
def trunc_poly_tensor_rank_le (R : Type*) [Semiring R] (n r : ℕ) : Prop :=
  ∃ (U V W : Matrix (Fin r) (Fin n) R),
    ∀ (i j k : Fin n),
      (∑ t : Fin r, W t k * U t i * V t j) =
        if (i : ℕ) + (j : ℕ) = (k : ℕ) then 1 else 0
