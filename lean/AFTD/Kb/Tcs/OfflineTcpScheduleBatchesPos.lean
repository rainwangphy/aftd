import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPSchedule

/-!
# offline_tcp_schedule_batches_pos

Topic: algorithms   Node: 589df19560bd

Provenance: helper lemma. scout/2611-33678-online-network-design-with-batch-processing.md:490

For any schedule sched on n jobs with 0 < n, the number of batches sched.m is strictly positive (0 < sched.m).
-/

/-- Any schedule for at least one job must use a positive number of batches. -/
theorem offline_tcp_schedule_batches_pos {n : ℕ} (hn : 0 < n)
    (sched : OfflineTCPSchedule n) : 0 < sched.m := by
  by_contra h
  have hm : sched.m = 0 := Nat.le_zero.mp (not_lt.mp h)
  have y : Fin sched.m := sched.batch ⟨0, hn⟩
  rw [hm] at y
  exact Fin.elim0 y
