import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.IsFeasibleOfflineTcpSchedule
import AFTD.Kb.Tcs.OfflineTcpBatchMaxCost
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# offline_tcp_batch_max_decision

Topic: algorithms   Node: f46ad28fd68b

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:1325

The offline TCP batch-maximum decision problem asks whether there exists a feasible schedule sched for instance I whose batch-maximum cost is at most L.
-/

/-- The offline TCP batch-maximum decision problem. -/
def offline_tcp_batch_max_decision (I : OfflineTCPInstance) (L : ℚ) : Prop := ∃ sched : OfflineTCPSchedule I.jobs.length,
    is_feasible_offline_tcp_schedule I sched ∧ offline_tcp_batch_max_cost I sched ≤ L
