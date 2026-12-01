import AFTD.Prelude

/-!
# collinear_three_center

Topic: estimation   Node: bdf139e4bfba

Provenance: formalization of a published result. Source: arXiv:2611.36858

Given a real number $a_0$, this is the finite set `Finset (ℝ × ℝ)` containing the three points $(-a_0, 0)$, $(0, 0)$, and $(a_0, 0)$.
-/

/-- Collinear three-point codebook in Finset (ℝ × ℝ) on the horizontal axis with spacing a0. -/
noncomputable def collinear_three_center (a0 : ℝ) : Finset (ℝ × ℝ) := {(-a0, 0), (0, 0), (a0, 0)}
