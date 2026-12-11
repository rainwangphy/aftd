import AFTD.Prelude

/-!
# tournament_parity_lambda

Topic: combinatorics   Node: dd677930a7e9

Provenance: formalization of a published result. Source: arXiv:2612.14000 Section 1.1

For a real number t, λ(t) is defined as t / 2 + Real.sqrt (1 + t^2 / 4).
-/

/-- The bounding function λ(t) = t/2 + sqrt(1 + t^2/4). -/
noncomputable def tournament_parity_lambda (t : ℝ) : ℝ := t / 2 + Real.sqrt (1 + t ^ 2 / 4)
