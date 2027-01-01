import AFTD.Prelude

/-!
# p5_triangle_color

Topic: combinatorics   Node: 353c67b38862

Provenance: formalization of a published result. Source: arXiv:2612.51107 Theorem 2.3, Section 2.3

The 4-edge-colouring on unordered pairs from 3 blocks {0, 1, 2}: internal edges within a block receive colour 0, edges between blocks 0 and 1 receive colour 1, edges between blocks 0 and 2 receive colour 2, and edges between blocks 1 and 2 receive colour 3.
-/

/-- The four-edge-colouring on pairs of three blocks for P5. -/
def p5_triangle_color (u v : Fin 3) : Fin 4 := match u, v with
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 0, 2 => 2
  | 2, 0 => 2
  | 1, 2 => 3
  | 2, 1 => 3
