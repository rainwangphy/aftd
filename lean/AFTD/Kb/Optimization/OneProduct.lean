import AFTD.Prelude

/-!
# oneProduct

Topic: integer_programming   Node: 7659163e3473

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 2

The 1-product M₁ ⊗₁ M₂ of two real matrices M₁ and M₂ has columns formed by stacking each column of M₁ on top of each column of M₂.
-/

/-- The 1-product of two matrices, with columns formed by stacking each column of the first on top of each column of the second. -/
def oneProduct {m₁ m₂ n₁ n₂ : Type*} (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₂ n₂ ℝ) :
    Matrix (m₁ ⊕ m₂) (n₁ × n₂) ℝ := fun r c => match r with
  | Sum.inl i => M₁ i c.1
  | Sum.inr i => M₂ i c.2
