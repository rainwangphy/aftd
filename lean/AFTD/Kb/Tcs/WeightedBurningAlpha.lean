import AFTD.Prelude

/-!
# weighted_burning_alpha

Topic: approximation   Node: 4b51efd05beb

Provenance: formalization of a published result. Source: arXiv:2612.02839 Lemma 4.3

The real constant weighted_burning_alpha is defined as 2 * Real.exp 2 / (Real.exp 2 - 1).
-/

/-- The burning approximation constant alpha = 2e^2 / (e^2 - 1). -/
noncomputable def weighted_burning_alpha : ℝ := 2 * Real.exp 2 / (Real.exp 2 - 1)
