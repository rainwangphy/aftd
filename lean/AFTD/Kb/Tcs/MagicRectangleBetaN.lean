import AFTD.Prelude

/-!
# magic_rectangle_beta_n

Topic: quantum   Node: 01f82d4c706f

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (7)

The real parameter beta_n = Real.sqrt (1 - 1 / (n : ℝ)) for a natural number n.
-/

/-- The bias parameter beta_n = sqrt(1 - 1/n) for the 2 x n magic rectangle game. -/
noncomputable def magic_rectangle_beta_n (n : ℕ) : ℝ := Real.sqrt (1 - 1 / (n : ℝ))
