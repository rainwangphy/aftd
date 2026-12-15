import AFTD.Prelude

/-!
# op_3630_sixth_order_condition_iff

Topic: information   Node: aedabaf633d9

Provenance: original. Related work: folklore

For every real number D ≥ 0 and every real number t, the inequality 17 ≤ (74 + 6 * D) * t * (1 - t) holds if and only if (1 - 2 * t)^2 ≤ (D + 1) / (D + 37 / 3).
-/

/-- Algebraic equivalence of the sixth-order boundary condition 17 ≤ (74 + 6D)t(1 - t) and the symmetry deviation bound. -/
theorem op_3630_sixth_order_condition_iff (D t : ℝ) (hD : 0 ≤ D) :
    17 ≤ (74 + 6 * D) * t * (1 - t) ↔ (1 - 2 * t) ^ 2 ≤ (D + 1) / (D + 37 / 3) := by
  have hpos : 0 < D + 37 / 3 := by linarith
  rw [le_div_iff₀ hpos]
  have h_eq : (D + 1) - (1 - 2 * t) ^ 2 * (D + 37 / 3) =
    (2 / 3) * ((74 + 6 * D) * t * (1 - t) - 17) := by ring
  constructor
  · intro h1
    linarith
  · intro h1
    linarith
