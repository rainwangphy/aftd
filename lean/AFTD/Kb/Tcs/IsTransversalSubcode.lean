import AFTD.Prelude
import AFTD.Kb.Tcs.CoordinateSubspace

/-!
# is_transversal_subcode

Topic: information   Node: 0c4deabf9e5d

Provenance: formalization of a published result. Source: arXiv:2612.27234 Definition 3.8 and Theorem 3.9

For fields F and K with an algebra structure making K an F-algebra, a natural number β, a K-subspace M of (Fin n → K), and an F-subspace C of (Fin n → K), is_transversal_subcode F K β M C asserts that M has K-dimension β + 1, C is contained in M, C has F-dimension equal to (finrank_F K) * β, and for every subset S of Fin n of size n - β + 1, the sum of C and the coordinate shortening M ∩ coordinate_subspace K S equals M.
-/

/-- Predicate asserting that M has K-dimension β + 1 and C is an F-subcode of dimension [K:F]*β transversal to all coordinate shortenings of size n - β + 1 in M. -/
def is_transversal_subcode (F K : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (β : ℕ) (M : Subspace K (Fin n → K)) (C : Subspace F (Fin n → K)) : Prop := Module.finrank K M = β + 1 ∧
  C ≤ Submodule.restrictScalars F M ∧
  Module.finrank F C = Module.finrank F K * β ∧
  ∀ S : Finset (Fin n), S.card = n - β + 1 →
    C ⊔ Submodule.restrictScalars F (M ⊓ coordinate_subspace K S) = Submodule.restrictScalars F M
