import AFTD.Prelude

/-!
# indicator_type_even

Topic: integer_programming   Node: 3ecd618249aa

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 3

For s ∈ Fin 3, the indicator vector indicator_type_even s : Fin 24 → ℝ taking value 1 on edge e : Fin 24 if e.val / 4 = 2 * s.val and 0 otherwise, indicating edges of type 2s among the 24 edges of the 6-cycle cluster graph.
-/

/-- Indicator vector A_s of edges of type 2s in the 6-cycle cluster graph. -/
def indicator_type_even (s : Fin 3) : Fin 24 → ℝ := fun e => if e.val / 4 = 2 * s.val then 1 else 0
