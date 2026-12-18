import AFTD.Prelude

/-!
# is_regular_pentagon

Topic: combinatorics   Node: e48543a9c809

Provenance: original. Related work: folklore

Given a dimension d and a map a from Fin 5 to EuclideanSpace ℝ (Fin d), a forms a regular pentagon centered at the origin if there exist vectors u and v in EuclideanSpace ℝ (Fin d) and real numbers r and θ₀ with r > 0, ‖u‖ = 1, ‖v‖ = 1, and inner ℝ u v = 0 such that for every k : Fin 5, a k = r • (Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 5) • u + Real.sin (θ₀ + 2 * Real.pi * (k.val : ℝ) / 5) • v).
-/

/-- Predicate asserting that five vectors in coordinate Euclidean space EuclideanSpace ℝ (Fin d) form the vertices of a regular pentagon centered at the origin. -/
def is_regular_pentagon (d : ℕ) (a : Fin 5 → EuclideanSpace ℝ (Fin d)) : Prop := ∃ (u v : EuclideanSpace ℝ (Fin d)) (r θ₀ : ℝ),
    0 < r ∧
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = (0 : ℝ) ∧
    ∀ k : Fin 5,
      a k = r • (Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / 5) • u +
                 Real.sin (θ₀ + 2 * Real.pi * (k.val : ℝ) / 5) • v)
