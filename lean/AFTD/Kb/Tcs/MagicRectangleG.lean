import AFTD.Prelude
import AFTD.Kb.Tcs.MagicRectangleH

/-!
# magic_rectangle_g

Topic: quantum   Node: f8ffaa6d77e4

Provenance: formalization of a published result. Source: arXiv:2612.01489 eq. (19)

The real coefficient g_n = (2 * (n : ℝ) - 3) / (2 * (n : ℝ) - 2) + 2 * ((n : ℝ) - 1) * magic_rectangle_h n.
-/

/-- The coefficient g_n = (2n - 3)/(2n - 2) + 2(n - 1) h_n. -/
noncomputable def magic_rectangle_g (n : ℕ) : ℝ := (2 * (n : ℝ) - 3) / (2 * (n : ℝ) - 2) + 2 * ((n : ℝ) - 1) * magic_rectangle_h n
