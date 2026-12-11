import AFTD.Prelude

/-!
# permanentRowMultilinear

Topic: algebraic_complexity   Node: edc2e7aa5df0

Provenance: formalization of a published result. Source: arXiv:2612.14642 Section 1, 'The Tensor Rank of the n x n Determinant over F2 is 2^n - n'

Given an explicit natural number n and an explicit commutative ring R, permanentRowMultilinear n R is the multilinear map of type MultilinearMap R (fun _ : Fin n => Fin n → R) R defined as the sum over all permutations sigma of Fin n of (MultilinearMap.mkPiAlgebra R (Fin n) R).compLinearMap (fun i => LinearMap.proj (sigma i)).
-/

/-- The permanent of an n x n matrix indexed by Fin n as a multilinear map in its rows. -/
def permanentRowMultilinear (n : ℕ) (R : Type*) [CommRing R] :
    MultilinearMap R (fun _ : Fin n => Fin n → R) R :=
  ∑ σ : Equiv.Perm (Fin n),
    (MultilinearMap.mkPiAlgebra R (Fin n) R).compLinearMap (fun i => LinearMap.proj (σ i))
