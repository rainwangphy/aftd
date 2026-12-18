import AFTD.Prelude
import AFTD.Kb.Tcs.FigureEightGraph
import AFTD.Kb.Tcs.GraphHasPropertyP

/-!
# figure_eight_3_4_has_property_p

Topic: graphs   Node: 45b5065ad27e

Provenance: original. Related work: scout/2612-24884-graph-operations-preserving-property-p.md:657

The figure-eight graph $\infty(3, 4)$ has property (P).
-/

noncomputable def figure_eight_3_4_A : Matrix (Fin (3 + 4 - 1)) (Fin (3 + 4 - 1)) ℝ :=
  !![ 2,  1,  1,  1,  0,  1;
      1,  0,  1,  0,  0,  0;
      1,  1,  0,  0,  0,  0;
      1,  0,  0,  1,  1,  0;
      0,  0,  0,  1,  0, -1;
      1,  0,  0,  0, -1, -1]

noncomputable def figure_eight_3_4_B : Matrix (Fin (3 + 4 - 1)) (Fin (3 + 4 - 1)) ℝ :=
  !![ 0,       0,       0,       1/2, -1/2,  1/2;
      0,       0,       1,      -1/2,  1/2, -1/2;
      0,       1,       0,      -1/2,  1/2, -1/2;
      1/2,    -1/2,    -1/2,     0,    1/2,  0;
     -1/2,     1/2,     1/2,     1/2,  0,   -1/2;
      1/2,    -1/2,    -1/2,     0,   -1/2,  0]

theorem figure_eight_3_4_hAB : figure_eight_3_4_A * figure_eight_3_4_B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals {
    simp [figure_eight_3_4_A, figure_eight_3_4_B, Matrix.mul_apply, Fin.sum_univ_six]
    try ring
  }

/-- The figure-eight graph with cycles of length 3 and 4 has property (P). -/
theorem figure_eight_3_4_has_property_p : graph_has_property_p (figure_eight_graph 3 4) := by
  use figure_eight_3_4_A
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [figure_eight_3_4_A, Matrix.transpose_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | rw [figure_eight_graph, SimpleGraph.fromRel_adj]
        simp [figure_eight_3_4_A]
        try decide
  · exact IsUnit.of_mul_eq_one figure_eight_3_4_B figure_eight_3_4_hAB
  · intro i
    rw [Matrix.inv_eq_right_inv figure_eight_3_4_hAB]
    fin_cases i <;> simp [figure_eight_3_4_B]
