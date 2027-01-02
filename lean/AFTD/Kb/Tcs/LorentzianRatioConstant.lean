import AFTD.Prelude

/-!
# lorentzian_ratio_constant

Topic: combinatorics   Node: 37bc72bd8143

Provenance: formalization of a published result. Source: arXiv:2612.49452, Sec. 1.1

For any integer M >= 1, c_M = 4^M / binom(2M, M) is the normalizing constant for Lorentzian permanent ratio bounds.
-/

/-- The ratio constant c_M = 4^M / choose(2M, M) for the permanent ratio bound. -/
noncomputable def lorentzian_ratio_constant (M : ℕ) : ℝ := (4 : ℝ) ^ M / ((2 * M).choose M : ℝ)
