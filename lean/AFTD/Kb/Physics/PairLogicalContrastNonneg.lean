import AFTD.Prelude
import AFTD.Kb.Physics.PairLogicalContrast

/-!
# pair_logical_contrast_nonneg

Topic: quantum_mechanics   Node: 9c1648034595

Provenance: helper lemma. knowledgebase, OP-3725

For every n, every family A of n−1 complex n×n matrices, and every x, y in ℂⁿ, pair_logical_contrast A x y is non-negative.
-/

/-- The logical contrast of any pair of vectors is non-negative. -/
theorem pair_logical_contrast_nonneg {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    0 ≤ pair_logical_contrast A x y := by
  unfold pair_logical_contrast
  positivity
