import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# scheduleLoad

Topic: online_algorithms   Node: d528b18100ee

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

For a list of job-start pairs sched : List (DemandStripJob × ℝ) and a real time t : ℝ, scheduleLoad sched t is the sum over all (j, s) in sched of if s ≤ t ∧ t < s + j.w then j.h else 0.
-/

/-- The total demand load at time t in [0, 1] for a list of scheduled jobs. -/
noncomputable def scheduleLoad (sched : List (DemandStripJob × ℝ)) (t : ℝ) : ℝ := (sched.map (fun (j, s) => if s ≤ t ∧ t < s + j.w then j.h else 0)).sum
