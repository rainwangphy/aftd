import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.OfflineTcpBatchJobs
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# offline_tcp_batch_max_cost

Topic: algorithms   Node: cf26866e0323

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:499

The batch-maximum cost of a schedule sched for an offline TCP instance I is the sum over all batches i of I.launchFee plus the maximum over all jobs j in batch i of (sched.launch i - I.jobs[j].release + I.jobs[j].processing).
-/

/-- The batch-maximum cost of an offline TCP schedule. -/
def offline_tcp_batch_max_cost (I : OfflineTCPInstance) (sched : OfflineTCPSchedule I.jobs.length) : ℚ := ∑ i : Fin sched.m,
    (I.launchFee + (offline_tcp_batch_jobs sched i).sup'
      (by
        obtain ⟨j, hj⟩ := sched.batch_surj i
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      (fun j => sched.launch i - I.jobs[j].release + I.jobs[j].processing))
