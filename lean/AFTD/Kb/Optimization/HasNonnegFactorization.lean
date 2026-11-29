import AFTD.Prelude

/-!
# HasNonnegFactorization

Topic: integer_programming   Node: 0a93091f127c

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 2

A real matrix M has a nonnegative factorization of size r if M = A * B for nonnegative matrices A and B with inner dimension r.
-/

/-- A matrix has a nonnegative factorization of size r if it factors as A * B with entrywise nonnegative A and B. -/
def HasNonnegFactorization {m n : Type*} (M : Matrix m n ℝ) (r : ℕ) : Prop := ∃ (A : Matrix m (Fin r) ℝ) (B : Matrix (Fin r) n ℝ),
    (∀ i k, 0 ≤ A i k) ∧ (∀ k j, 0 ≤ B k j) ∧ M = A * B
