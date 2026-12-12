import AFTD.Prelude

/-!
# magic_rectangle_optimal_prob

Topic: quantum   Node: 01203a68caf1

Provenance: formalization of a published result. Source: arXiv:2612.01489, Eq. 13

For a natural number n, magic_rectangle_optimal_prob n is the real number (1 + Real.sqrt (1 - 1 / (n : ℝ))) / 2.
-/

/-- The function mapping n to the real number (1 + sqrt(1 - 1/n))/2 (arXiv:2612.01489 Eq. 13). -/
noncomputable def magic_rectangle_optimal_prob (n : ℕ) : ℝ := (1 + Real.sqrt (1 - 1 / (n : ℝ))) / 2
