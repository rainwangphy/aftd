import AFTD.Prelude
import AFTD.Kb.Tcs.MultilinearTensorRankLe

/-!
# multilinear_tensor_rank

Topic: algebraic_complexity   Node: e9880833ad22

Provenance: formalization of a published result. Source: arXiv:2612.14642 Section 1, 'The Tensor Rank of the n x n Determinant over F2 is 2^n - n'

The tensor rank of a multilinear form T on n row vectors of length n over a commutative ring R is the infimum of natural numbers r such that T has tensor rank at most r.
-/

/-- The tensor rank of a multilinear form on n rows is the minimum number of rank-1 forms needed to sum to it. -/
noncomputable def multilinear_tensor_rank {n : ℕ} {R : Type*} [CommRing R]
    (T : MultilinearMap R (fun _ : Fin n => Fin n → R) R) : ℕ :=
  sInf {r : ℕ | multilinear_tensor_rank_le T r}
