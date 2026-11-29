import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.OfflineTcpBatchJobs
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# offline_tcp_batch_duration

Topic: algorithms   Node: a3cbfb951b49

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:490

For an offline TCP instance I, a schedule sched on I.jobs.length jobs, and a batch index i : Fin sched.m, offline_tcp_batch_duration I sched i is the maximum processing time of the jobs assigned to batch i.
-/

/-- The processing duration of batch i in an offline TCP instance schedule. -/
def offline_tcp_batch_duration (I : OfflineTCPInstance) (sched : OfflineTCPSchedule I.jobs.length) (i : Fin sched.m) : ℚ := (offline_tcp_batch_jobs sched i).sup'
    (by
      obtain ⟨j, hj⟩ := sched.batch_surj i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    (fun j => I.jobs[j].processing)
