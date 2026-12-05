import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# demand_strip_job_witness

Topic: online_algorithms   Node: 927b7aee63d2

Provenance: helper lemma. arXiv:2612.06240 Section 1.1

There exists a job j of type DemandStripJob with duration j.w ≤ 1 / 2 and demand j.h = 1.
-/

/-- Sanity witness: there exists a narrow job of duration 1/2 and demand 1. -/
theorem demand_strip_job_witness : ∃ j : DemandStripJob, j.w ≤ 1 / 2 ∧ j.h = 1 :=
  ⟨⟨1 / 2, 1, by norm_num, by norm_num, by norm_num⟩, le_rfl, rfl⟩
