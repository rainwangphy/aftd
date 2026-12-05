import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob
import AFTD.Kb.Tcs.SchedulePeak
import AFTD.Kb.Tcs.IsValidSchedule

/-!
# demandStripOpt

Topic: online_algorithms   Node: 28e96072c46b

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

For a list of jobs jobs : List DemandStripJob, the offline optimum peak load demandStripOpt jobs is the real infimum sInf {schedulePeak sched | (sched : List (DemandStripJob × ℝ)) (_ : isValidSchedule jobs sched)} over all valid schedules sched.
-/

/-- The offline optimum peak load OPT for a list of jobs in demand strip packing. -/
noncomputable def demandStripOpt (jobs : List DemandStripJob) : ℝ := sInf {schedulePeak sched | (sched : List (DemandStripJob × ℝ)) (_ : isValidSchedule jobs sched)}
