import AFTD.Prelude
import AFTD.Kb.Tcs.P5TriangleColor

/-!
# p5_triangle_color_comm

Topic: combinatorics   Node: e8315ea86292

Provenance: helper lemma. arXiv:2612.51107 Section 2.3

The 3-block triangle edge colouring is symmetric in its two arguments.
-/

/-- Symmetry of the three-block triangle colouring. -/
theorem p5_triangle_color_comm (u v : Fin 3) : p5_triangle_color u v = p5_triangle_color v u := by
  fin_cases u <;> fin_cases v <;> rfl
