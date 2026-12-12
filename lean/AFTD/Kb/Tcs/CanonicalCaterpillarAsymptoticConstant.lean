import AFTD.Prelude

/-!
# canonical_caterpillar_asymptotic_constant

Topic: graphs   Node: 2aafd44d38b0

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 7, para. 2

For a natural number Δ, `canonical_caterpillar_asymptotic_constant Δ : ℚ` is the rational number `((2 * (Δ : ℚ) - 1) * (2 * (Δ : ℚ) - 3)) / (((Δ : ℚ) - 1) * (5 * (Δ : ℚ) - 7))`.
-/

/-- The asymptotic constant c_Δ for the ratio of maximizing diameter to order in OP-3500. -/
def canonical_caterpillar_asymptotic_constant (Δ : ℕ) : ℚ := ((2 * (Δ : ℚ) - 1) * (2 * (Δ : ℚ) - 3)) / (((Δ : ℚ) - 1) * (5 * (Δ : ℚ) - 7))
