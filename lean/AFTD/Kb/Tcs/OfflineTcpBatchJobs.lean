import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPSchedule

/-!
# offline_tcp_batch_jobs

Topic: algorithms   Node: 5f25c1a2c96d

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:490

For a schedule sched on n jobs and a batch index i : Fin sched.m, offline_tcp_batch_jobs sched i is the finset of all job indices j : Fin n assigned to batch i, that is, those satisfying sched.batch j = i.
-/

/-- The finset of job indices assigned to batch i in a schedule. -/
def offline_tcp_batch_jobs {n : ℕ} (sched : OfflineTCPSchedule n) (i : Fin sched.m) : Finset (Fin n) := Finset.univ.filter (fun j => sched.batch j = i)
