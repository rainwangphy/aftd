import AFTD.Prelude

/-!
# even_cycle_shortcut_energy

Topic: graphs   Node: 0fba3888257a

Provenance: formalization of a published result. Source: scout/2612-13631-asymptotically-optimal-edge-placement-for-algebraic-connect.md

The quadratic form on R^(2k) associated with gap index g and integer offsets h evaluated at y is the sum over 1 ≤ j < 2k with j ≠ g of (y_{j-1} + y_j)² plus the sum over j of h_j y_j².
-/

/-- Quadratic energy form associated with path cuts at gap index g and offset sequence h on 2k endpoints. -/
def even_cycle_shortcut_energy (k : ℕ) (g : ℕ) (h : Fin (2 * k) → ℤ) (y : Fin (2 * k) → ℝ) : ℝ := (∑ j : Fin (2 * k), if 1 ≤ j.val ∧ j.val ≠ g then (y ⟨j.val - 1, by have := j.isLt; omega⟩ + y j)^2 else 0) + ∑ j : Fin (2 * k), (h j : ℝ) * (y j)^2
