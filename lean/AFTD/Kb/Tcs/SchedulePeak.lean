import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob
import AFTD.Kb.Tcs.ScheduleLoad

/-!
# schedulePeak

Topic: online_algorithms   Node: 9c3905bdc948

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

For a list of job-start pairs sched : List (DemandStripJob × ℝ), the peak load schedulePeak sched is the real supremum sSup {scheduleLoad sched t | t ∈ Set.Icc (0 : ℝ) 1} over the unit interval [0, 1].
-/

/-- The peak load of a schedule over the unit time horizon [0, 1]. -/
noncomputable def schedulePeak (sched : List (DemandStripJob × ℝ)) : ℝ := sSup {scheduleLoad sched t | t ∈ Set.Icc (0 : ℝ) 1}
