import AFTD.Prelude

/-!
# pair_logical_contrast

Topic: quantum_mechanics   Node: ce4f122f3671

Provenance: formalization of a published result. Source: knowledgebase, OP-3725

For a family A of n−1 complex n×n matrices and two vectors x and y in ℂⁿ, the pair logical contrast is (1/2) ∑_{j=0}^{n-2} (Re(x† A_j x - y† A_j y))².
-/

/-- The logical contrast (1/2) ∑_j (x† A_j x - y† A_j y)² of an orthonormal pair x, y with respect to an observable family A. -/
noncomputable def pair_logical_contrast {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ((dotProduct (star x) (Matrix.mulVec (A j) x) - dotProduct (star y) (Matrix.mulVec (A j) y)).re) ^ 2
