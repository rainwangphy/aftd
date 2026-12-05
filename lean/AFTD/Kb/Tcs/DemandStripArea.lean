import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# demandStripArea

Topic: online_algorithms   Node: d94f2a2950a6

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

The total area demandStripArea jobs of a list of jobs is the sum of the products j.w * j.h over all jobs j in the list.
-/

/-- Total area A of a list of jobs, defined as the sum of w_j * h_j. -/
noncomputable def demandStripArea (jobs : List DemandStripJob) : ℝ := (jobs.map (fun j => j.w * j.h)).sum
