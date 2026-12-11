import AFTD.Prelude

/-!
# degree_gap_bound

Topic: graphs   Node: ea67f806cca6

Provenance: formalization of a published result. Source: arXiv:2612.16388, Section 3, definition of D_r

For a natural number r, degree_gap_bound r is the real number r * (r + 1)^2 / 2.
-/

/-- Discrepancy parameter D_r = r*(r+1)^2/2 as a real number. -/
noncomputable def degree_gap_bound (r : ℕ) : ℝ := (r * (r + 1) ^ 2 : ℝ) / 2
