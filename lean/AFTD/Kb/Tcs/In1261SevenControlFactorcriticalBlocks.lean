import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1277SevenBlock0Factorcritical
import AFTD.Kb.Tcs.In1277SevenBlock1Factorcritical
import AFTD.Kb.Tcs.In1277SevenBlock2Factorcritical
import AFTD.Kb.Tcs.In1277SevenBlock3Factorcritical

/-!
# in1261_seven_control_factorcritical_blocks

Topic: graphs   Node: 92ef8b78b8c2

Provenance: helper lemma. OP-1957: seven-by-seven boundary control, experiment 43349, arXiv:2611.22690.

Each of the four displayed seven-vertex induced blocks of the control graph is 1-factor-critical.
-/

theorem in1261_seven_control_factorcritical_blocks :
    let A : Finset (Fin 28) := {0,1,2,3,4,5,6};
    let B : Finset (Fin 28) := {7,8,9,10,11,12,13};
    let C : Finset (Fin 28) := {14,15,16,17,18,19,20};
    let D : Finset (Fin 28) := {21,22,23,24,25,26,27};
    is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ A}) 1 ∧
    is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ B}) 1 ∧
    is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ C}) 1 ∧
    is_k_factor_critical (in1261_seven_graph.induce {v | v ∈ D}) 1 := by
  exact ⟨in1277_seven_block_0_factorcritical, in1277_seven_block_1_factorcritical, in1277_seven_block_2_factorcritical, in1277_seven_block_3_factorcritical⟩
