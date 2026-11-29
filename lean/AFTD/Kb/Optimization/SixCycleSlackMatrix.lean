import AFTD.Prelude
import AFTD.Kb.Optimization.ClusterGraphIncidenceMatrix
import AFTD.Kb.Optimization.IndicatorTypesConsecutive
import AFTD.Kb.Optimization.SixCycleSlackL

/-!
# six_cycle_slack_matrix

Topic: integer_programming   Node: f99411c384b4

Provenance: formalization of a published result. Source: arXiv:2611.33631, Section 3, equation (3.1)

The 24 × 39 real slack block matrix six_cycle_slack_matrix : Matrix (Fin 24) (Fin 39) ℝ whose (e, j) entry is indicator_types_consecutive ⟨j.val / 13, by omega⟩ e if j.val % 13 = 0, and indicator_types_consecutive ⟨j.val / 13, by omega⟩ e + six_cycle_slack_L * cluster_graph_incidence_matrix e ⟨j.val % 13 - 1, by omega⟩ otherwise.
-/

/-- The 24 × 39 slack block matrix S of the 6-cycle cluster graph. -/
def six_cycle_slack_matrix : Matrix (Fin 24) (Fin 39) ℝ := Matrix.of fun e j =>
    let t : Fin 3 := ⟨j.val / 13, by omega⟩
    let rem := j.val % 13
    if h : rem = 0 then
      indicator_types_consecutive t e
    else
      let v : Fin 12 := ⟨rem - 1, by omega⟩
      indicator_types_consecutive t e + six_cycle_slack_L * cluster_graph_incidence_matrix e v
