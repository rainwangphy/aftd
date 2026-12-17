import AFTD.Prelude
import AFTD.Kb.Tcs.FigureEightGraph
import AFTD.Kb.Tcs.GraphHasPropertyP

/-!
# figure_eight_3_3_has_property_p

Topic: graphs   Node: 896500f39937

Provenance: original. Related work: scout/2612-24884-graph-operations-preserving-property-p.md:657

The figure-eight graph $\infty(3, 3)$ has property (P).
-/

/-- The figure-eight graph with two 3-cycles has property (P). -/
theorem figure_eight_3_3_has_property_p : graph_has_property_p (figure_eight_graph 3 3) := by
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    !![3,1,1,1,-1; 1,0,1,0,0; 1,1,0,0,0; 1,0,0,1,1; -1,0,0,1,1]
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0,0,0,(1/2 : ℝ),-(1/2 : ℝ);
       0,0,1,-(1/2),1/2;
       0,1,0,-(1/2),1/2;
       (1/2 : ℝ),-(1/2),-(1/2),0,1/2;
       -(1/2),1/2,1/2,1/2,0]
  have hsym : A.transpose = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsp : ∀ i j : Fin 5, i ≠ j →
      (A i j ≠ 0 ↔ (figure_eight_graph 3 3).Adj i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [A, figure_eight_graph, SimpleGraph.fromRel]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hAunit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, hAB⟩
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hdiag : ∀ i : Fin 5, A⁻¹ i i = 0 := by
    intro i
    rw [hinv]
    fin_cases i <;> simp [B]
  exact ⟨A, hsym, hsp, hAunit, hdiag⟩
