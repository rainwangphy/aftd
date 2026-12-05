import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob
import AFTD.Kb.Tcs.SchedulePeak
import AFTD.Kb.Tcs.AlternatingFirstFitSchedule

/-!
# alternatingFirstFitPeak

Topic: online_algorithms   Node: e5e38534caf0

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 2.1

For a real shift U : ℝ and a list of jobs jobs : List DemandStripJob, alternatingFirstFitPeak U jobs is defined as schedulePeak (alternatingFirstFitSchedule U jobs).
-/

/-- The peak load ALG(U, jobs) achieved by alternating First Fit. -/
noncomputable def alternatingFirstFitPeak (U : ℝ) (jobs : List DemandStripJob) : ℝ := schedulePeak (alternatingFirstFitSchedule U jobs)
