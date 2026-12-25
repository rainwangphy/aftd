import AFTD.Prelude

/-!
# polystochastic_M_3

Topic: combinatorics   Node: 34416aced22e

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1 line 99

The real d-dimensional matrix M_3^d of order 3, denoted polystochastic_M_3 d, is the function from (Fin d → Fin 3) to ℝ whose entry at α is 1 if the sum ∑ i : Fin d, (α i : ℕ) is congruent to 0 modulo 3, and 0 otherwise.
-/

/-- The real d-dimensional matrix M_3^d of order 3 with entry 1 when coordinates sum to 0 mod 3. -/
def polystochastic_M_3 (d : ℕ) (α : Fin d → Fin 3) : ℝ := if (∑ i : Fin d, (α i : ℕ)) % 3 = 0 then 1 else 0
