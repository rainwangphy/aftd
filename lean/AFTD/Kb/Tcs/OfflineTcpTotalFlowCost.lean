import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.OfflineTcpBatchJobs
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# offline_tcp_total_flow_cost

Topic: algorithms   Node: bb80b75eb74c

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:494

The total-flow cost of a schedule sched for an offline TCP instance I is sched.m * I.launchFee + ∑ i : Fin sched.m, ∑ j ∈ offline_tcp_batch_jobs sched i, (sched.launch i + I.jobs[j].processing - I.jobs[j].release).
-/

/-- The total-flow cost of an offline TCP schedule. -/
def offline_tcp_total_flow_cost (I : OfflineTCPInstance) (sched : OfflineTCPSchedule I.jobs.length) : ℚ := (sched.m : ℚ) * I.launchFee +
    ∑ i : Fin sched.m, ∑ j ∈ offline_tcp_batch_jobs sched i,
      (sched.launch i + I.jobs[j].processing - I.jobs[j].release)
