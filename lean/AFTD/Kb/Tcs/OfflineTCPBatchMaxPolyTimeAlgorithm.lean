import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTcpBatchMaxDecision
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# OfflineTCPBatchMaxPolyTimeAlgorithm

Topic: algorithms   Node: d03a354dd3bd

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:1325

A polynomial-time algorithm for offline TCP batch-maximum decision consists of an evaluation function eval mapping an instance I and bound L to a pair of a boolean answer and a step count in ℕ, a polynomial step bound bounded by (I.jobs.length + 1)^C for some constant C : ℕ, and a proof sound that the boolean output is true if and only if offline_tcp_batch_max_decision I L holds.
-/

/-- A polynomial-time algorithm deciding the offline TCP batch-maximum problem. -/
structure OfflineTCPBatchMaxPolyTimeAlgorithm where
  eval : OfflineTCPInstance → ℚ → Bool × ℕ
  step_bound : ∃ C : ℕ, ∀ (I : OfflineTCPInstance) (L : ℚ), (eval I L).2 ≤ (I.jobs.length + 1) ^ C
  sound : ∀ (I : OfflineTCPInstance) (L : ℚ), (eval I L).1 = true ↔ offline_tcp_batch_max_decision I L
