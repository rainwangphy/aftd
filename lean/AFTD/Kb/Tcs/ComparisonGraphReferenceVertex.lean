import AFTD.Prelude

/-!
# comparison_graph_reference_vertex

Topic: np_completeness   Node: e1d80698aff9

Provenance: helper lemma. scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:533

If r0 and r1 are colors in Fin 3 with r0 = 0 and r1 = 1, and r2 is different from both r0 and r1, then r2 = 2.
-/

/-- In a reference triangle with colors in Fin 3, pinning two vertices to 0 and 1 forces the third adjacent vertex to have color 2. -/
theorem comparison_graph_reference_vertex (r0 r1 r2 : Fin 3)
    (h0 : r0 = 0) (h1 : r1 = 1) (h20 : r2 ≠ r0) (h21 : r2 ≠ r1) : r2 = 2 := by
  omega
