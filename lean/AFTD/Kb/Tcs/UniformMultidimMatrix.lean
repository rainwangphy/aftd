import AFTD.Prelude

/-!
# uniform_multidim_matrix

Topic: combinatorics   Node: 14fca1a080c3

Provenance: formalization of a published result. Source: arXiv:2612.38702, Section 1

The uniform d-dimensional matrix J_n^d of order n has all entries equal to 1/n.
-/

/-- The uniform d-dimensional matrix J_n^d of order n has all entries equal to 1/n. -/
noncomputable def uniform_multidim_matrix (d n : ℕ) : (Fin d → Fin n) → ℝ := fun _ => 1 / (n : ℝ)
