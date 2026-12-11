import AFTD.Prelude

/-!
# op_3312_conjectured_bound_ge_sq

Topic: graphs   Node: 49fe3ce12e3d

Provenance: helper lemma. arXiv:2612.12043, Section 5

For any natural number k and non-negative real numbers a and b, if (k : ℝ) * a + b = 1 and (k : ℝ) * a^2 + b^2 = 4 * δ, then δ^2 ≤ ((k : ℝ) * a^3 + b^3) / 16.
-/

/-- Algebraic consistency check: the conjectured asymptotic minimum is always at least δ^2. -/
theorem op_3312_conjectured_bound_ge_sq (k : ℕ) (δ a b : ℝ)
    (h_lin : (k : ℝ) * a + b = 1) (h_quad : (k : ℝ) * a ^ 2 + b ^ 2 = 4 * δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    δ ^ 2 ≤ ((k : ℝ) * a ^ 3 + b ^ 3) / 16 := by
  have expand : ((k : ℝ) * a ^ 3 + b ^ 3) * ((k : ℝ) * a + b)
      - ((k : ℝ) * a ^ 2 + b ^ 2) ^ 2 = (k : ℝ) * a * b * (a - b) ^ 2 := by
    ring
  rw [h_lin, h_quad] at expand
  have nonneg : 0 ≤ (k : ℝ) * a * b * (a - b) ^ 2 := by positivity
  nlinarith
