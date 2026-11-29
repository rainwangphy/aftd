import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTcpTotalFlowDecision
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# OfflineTCPTotalFlowPolyTimeAlgorithm

Topic: algorithms   Node: 16590687c85e

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:1325

A polynomial-time algorithm for offline TCP total-flow decision consists of an evaluation function eval mapping an instance I and bound L to a pair of a boolean answer and a step count in ℕ, a polynomial step bound bounded by (I.jobs.length + 1)^C for some constant C : ℕ, and a proof sound that the boolean output is true if and only if offline_tcp_total_flow_decision I L holds.
-/

/-- A polynomial-time algorithm deciding the offline TCP total-flow problem. -/
structure OfflineTCPTotalFlowPolyTimeAlgorithm where
  eval : OfflineTCPInstance → ℚ → Bool × ℕ
  step_bound : ∃ C : ℕ, ∀ (I : OfflineTCPInstance) (L : ℚ), (eval I L).2 ≤ (I.jobs.length + 1) ^ C
  sound : ∀ (I : OfflineTCPInstance) (L : ℚ), (eval I L).1 = true ↔ offline_tcp_total_flow_decision I L
