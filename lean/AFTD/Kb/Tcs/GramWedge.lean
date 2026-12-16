import AFTD.Prelude

/-!
# gram_wedge

Topic: algebraic_complexity   Node: 54d3b9ac7f32

Provenance: formalization of a published result. Source: arXiv:2612.24224, Section 4.1

Given a natural number b and two functions u, v : Fin b × Fin b → ℝ, gram_wedge u v is defined as the real matrix with rows and columns indexed by Fin b × Fin b, whose entry at (x, y) is u x * v y - v x * u y.
-/

/-- The wedge product u ∧ v = u vᵀ - v uᵀ as a skew-symmetric matrix on Fin b × Fin b. -/
def gram_wedge {b : ℕ} (u v : Fin b × Fin b → ℝ) : Matrix (Fin b × Fin b) (Fin b × Fin b) ℝ := open Matrix in
  of fun x y => u x * v y - v x * u y
