import AFTD.Prelude
import AFTD.Kb.Tcs.IsCoordinateSymmetric
import AFTD.Kb.Tcs.IsKLineFree

/-!
# kappa_sym

Topic: combinatorics   Node: 4d5354adb217

Provenance: formalization of a published result. Source: arXiv:2612.00469 Sec. 1

For natural numbers t and r, the coordinate-symmetric bracket ceiling κ_sym(t, r) is the supremum of all natural numbers K such that for every dimension n ≥ 1, there exists a coordinate-symmetric r-colouring C : (Fin n → Fin t) → Fin r that is K-line-free.
-/

/-- The coordinate-symmetric bracket ceiling kappa_sym(t, r) for Hales-Jewett numbers. -/
noncomputable def kappa_sym (t r : ℕ) : ℕ := sSup {K : ℕ | ∀ n : ℕ, 1 ≤ n → ∃ C : (Fin n → Fin t) → Fin r, is_coordinate_symmetric C ∧ is_k_line_free K C}
