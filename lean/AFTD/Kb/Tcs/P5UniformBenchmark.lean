import AFTD.Prelude

/-!
# p5_uniform_benchmark

Topic: combinatorics   Node: 8ee27dddeae5

Provenance: formalization of a published result. Source: arXiv:2612.51107 equation (1.1) and Section 2.3

The uniform independent edge-colouring rainbow benchmark density for the path graph P_5 with 4 edges and 4 colours, defined as (Nat.factorial 4 : ℚ) / (4 ^ 4 : ℚ).
-/

/-- The uniform independent edge-colouring rainbow benchmark density for P5. -/
def p5_uniform_benchmark : ℚ := (Nat.factorial 4 : ℚ) / (4 ^ 4 : ℚ)
