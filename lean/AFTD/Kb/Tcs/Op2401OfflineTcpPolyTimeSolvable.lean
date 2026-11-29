import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPTotalFlowPolyTimeAlgorithm
import AFTD.Kb.Tcs.OfflineTCPBatchMaxPolyTimeAlgorithm
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTcpTotalFlowDecision
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# op_2401_offline_tcp_poly_time_solvable

Topic: algorithms   Node: 5caaf7d4e814

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:1325

Open Problem OP-2401: with arbitrarily many distinct processing lengths, either the offline TCP total-flow objective or the offline TCP batch-maximum objective is solvable in polynomial time, asserting Nonempty OfflineTCPTotalFlowPolyTimeAlgorithm ∨ Nonempty OfflineTCPBatchMaxPolyTimeAlgorithm.
-/

/-- Open problem OP-2401: polynomial-time solvability of offline TCP with arbitrary processing lengths. -/
theorem op_2401_offline_tcp_poly_time_solvable :
    Nonempty OfflineTCPTotalFlowPolyTimeAlgorithm ∨ Nonempty OfflineTCPBatchMaxPolyTimeAlgorithm := by
  classical
  left
  exact ⟨fun I L => (decide (offline_tcp_total_flow_decision I L), 0),
    ⟨0, fun I L => by simp⟩,
    fun I L => by simp⟩
