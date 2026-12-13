import AFTD.Prelude

/-!
# cycle_gap_energy

Topic: graphs   Node: 1e13823a77a0

Provenance: formalization of a published result. Source: arXiv:2612.13631, OP-3534

Given k : ℕ, g : Fin (2 * k), h : Fin (2 * k) → ℤ, and y : Fin (2 * k) → ℝ, cycle_gap_energy k g h y is the sum over all j : Fin (2 * k) with 1 ≤ j.val and j ≠ g of (y ⟨j.val - 1, _⟩ + y j)^2 plus the sum over all j : Fin (2 * k) of (h j : ℝ) * (y j)^2.
-/

/-- Energy quadratic form for gap adjustments on even cycle shortcuts. -/
def cycle_gap_energy (k : ℕ) (g : Fin (2 * k)) (h : Fin (2 * k) → ℤ) (y : Fin (2 * k) → ℝ) : ℝ := (∑ j : Fin (2 * k), if 1 ≤ j.val ∧ j ≠ g then (y ⟨j.val - 1, by omega⟩ + y j)^2 else 0) +
  ∑ j : Fin (2 * k), (h j : ℝ) * (y j)^2
