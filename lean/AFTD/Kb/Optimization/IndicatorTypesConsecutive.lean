import AFTD.Prelude

/-!
# indicator_types_consecutive

Topic: integer_programming   Node: 37805fc81884

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 3

For t ∈ Fin 3, the indicator vector indicator_types_consecutive t : Fin 24 → ℝ taking value 1 on edge e : Fin 24 if e.val / 4 equals (2 * t.val + 2) % 6, (2 * t.val + 3) % 6, or (2 * t.val + 4) % 6, and 0 otherwise, indicating edges of consecutive types 2t+2, 2t+3, 2t+4 modulo 6 among the 24 edges of the 6-cycle cluster graph.
-/

/-- Indicator vector X_t of edges of types 2t+2, 2t+3, 2t+4 mod 6 in the 6-cycle cluster graph. -/
def indicator_types_consecutive (t : Fin 3) : Fin 24 → ℝ := fun e =>
    let j := e.val / 4
    let t0 := (2 * t.val + 2) % 6
    let t1 := (2 * t.val + 3) % 6
    let t2 := (2 * t.val + 4) % 6
    if j = t0 ∨ j = t1 ∨ j = t2 then 1 else 0
