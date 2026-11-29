import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.OfflineTcpBatchDuration
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# is_feasible_offline_tcp_schedule

Topic: algorithms   Node: 65cf1f98fc7b

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:490

A schedule sched for an offline TCP instance I is feasible if every job is launched at or after its release time (for all i and j with sched.batch j = i, I.jobs[j].release ≤ sched.launch i) and batches do not overlap (for any i₁ < i₂, sched.launch i₁ + offline_tcp_batch_duration I sched i₁ ≤ sched.launch i₂).
-/

/-- Feasibility of an offline TCP schedule: release times respected and batches non-overlapping. -/
def is_feasible_offline_tcp_schedule (I : OfflineTCPInstance) (sched : OfflineTCPSchedule I.jobs.length) : Prop := (∀ (i : Fin sched.m) (j : Fin I.jobs.length), sched.batch j = i →
    I.jobs[j].release ≤ sched.launch i) ∧
  (∀ (i₁ i₂ : Fin sched.m), i₁.val < i₂.val →
    sched.launch i₁ + offline_tcp_batch_duration I sched i₁ ≤ sched.launch i₂)
