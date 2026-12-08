import AFTD.Prelude

/-!
# base_trilinear_allowed

Topic: algebraic_complexity   Node: 1349e56a5edd

Provenance: formalization of a published result. Source: arXiv:2612.07975 equation (1) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

A triple $(i, j, k) \in \text{Fin } 2 \times \text{Fin } 3 \times \text{Fin } 2$ is allowed if it is one of the six triples $(0,0,0)$, $(0,1,0)$, $(0,2,0)$, $(1,1,0)$, $(1,2,0)$, $(0,0,1)$ appearing in the base matrix multiplication trace.
-/

/-- Boolean indicator of the six allowed index triples in the base trilinear form tr(A_0 B_0 C_0). -/
def base_trilinear_allowed (i : Fin 2) (j : Fin 3) (k : Fin 2) : Bool :=
  (i == 0 && j == 0 && k == 0) ||
  (i == 0 && j == 1 && k == 0) ||
  (i == 0 && j == 2 && k == 0) ||
  (i == 1 && j == 1 && k == 0) ||
  (i == 1 && j == 2 && k == 0) ||
  (i == 0 && j == 0 && k == 1)
