import AFTD.Prelude

/-!
# detRowMultilinear

Topic: algebraic_complexity   Node: 8f377f0b94b6

Provenance: formalization of a published result. Source: arXiv:2612.14642 Section 1, 'The Tensor Rank of the n x n Determinant over F2 is 2^n - n'

Given an explicit natural number n and an explicit commutative ring R, detRowMultilinear n R is the multilinear map of type MultilinearMap R (fun _ : Fin n => Fin n → R) R obtained by taking the underlying multilinear map of Matrix.detRowAlternating on Fin n.
-/

/-- The determinant of an n x n matrix indexed by Fin n as a multilinear map in its rows. -/
def detRowMultilinear (n : ℕ) (R : Type*) [CommRing R] :
    MultilinearMap R (fun _ : Fin n => Fin n → R) R :=
  (Matrix.detRowAlternating : (Fin n → R) [⋀^Fin n]→ₗ[R] R).toMultilinearMap
