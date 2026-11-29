import AFTD.Prelude
import AFTD.Kb.Tcs.IsMdsCode

/-!
# is_self_orthogonal_mds_code

Topic: information   Node: af259cbc704f

Provenance: formalization of a published result. Source: arXiv:2611.30048 Subsection 2.1

For a finite field F with decidable equality, natural numbers n and k, and an F-subspace C of (Fin n → F), `is_self_orthogonal_mds_code n k C` asserts that C is self-orthogonal under the standard Euclidean dot product (for all u, v in C, ∑ i : Fin n, u i * v i = 0) and C is an MDS code of length n and dimension k (`is_mds_code n k C`).
-/

/-- A linear code C ≤ F^n is self-orthogonal MDS if it is self-orthogonal under the standard Euclidean dot product and is an MDS code of dimension k. -/
def is_self_orthogonal_mds_code {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (C : Subspace F (Fin n → F)) : Prop := (∀ u ∈ C, ∀ v ∈ C, ∑ i : Fin n, u i * v i = 0) ∧ is_mds_code n k C
