import AFTD.Prelude

/-!
# is_circle_regular_rotation

Topic: graphs   Node: 24d0cbf06edf

Provenance: formalization of a published result. Source: OP-3097

A point configuration a : Fin k → ℝ is a circle rotation of the regular k-point arrangement if there exist a real offset c and a permutation σ of Fin k such that for each i : Fin k, a(σ(i)) differs from c + i/k by an integer.
-/

/-- Predicate that k points on the circle form a rotation of the evenly spaced configuration {0, 1/k, ..., (k-1)/k}. -/
def is_circle_regular_rotation (k : ℕ) (a : Fin k → ℝ) : Prop := ∃ (c : ℝ) (σ : Equiv.Perm (Fin k)), ∀ i : Fin k, ∃ (z : ℤ), a (σ i) - (c + (i : ℝ) / (k : ℝ)) = z
