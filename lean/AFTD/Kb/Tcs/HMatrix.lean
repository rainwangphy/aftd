import AFTD.Prelude

/-!
# h_matrix

Topic: combinatorics   Node: b1ec6554d3d1

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1

The real d-dimensional matrix H_3^d of order 3 has real entry 1/2 if the sum of the coordinates modulo 3 is 0 or 1, and real entry 0 otherwise.
-/

/-- The real d-dimensional matrix H_3^d of order 3 with entries 1/2 if the sum of coordinates modulo 3 is 0 or 1, and 0 otherwise. -/
noncomputable def h_matrix (d : ℕ) : (Fin d → Fin 3) → ℝ := fun α => if (∑ i : Fin d, (α i).val) % 3 = 0 ∨ (∑ i : Fin d, (α i).val) % 3 = 1 then (1/2 : ℝ) else 0
