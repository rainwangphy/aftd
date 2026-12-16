import AFTD.Prelude

/-!
# is_orthonormal_pair

Topic: quantum_mechanics   Node: db6f03a3b0b6

Provenance: formalization of a published result. Source: knowledgebase, OP-3725

Two vectors x and y in ℂⁿ are orthonormal if their standard Hermitian inner products satisfy ⟨x, x⟩ = 1, ⟨y, y⟩ = 1, and ⟨x, y⟩ = 0.
-/

/-- Predicate that two vectors in ℂⁿ are orthonormal with respect to the standard Hermitian inner product. -/
def is_orthonormal_pair {n : ℕ} (x y : Fin n → ℂ) : Prop :=
  dotProduct (star x) x = 1 ∧ dotProduct (star y) y = 1 ∧ dotProduct (star x) y = 0
