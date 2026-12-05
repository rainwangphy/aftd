import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# demandStripNarrowMax

Topic: online_algorithms   Node: 9bc52e04c9b3

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

The maximum narrow demand demandStripNarrowMax jobs is the fold over jobs starting at 0 taking max j.h acc when j.w ≤ 1 / 2, representing the maximum demand among narrow jobs or 0 if none exist.
-/

/-- Maximum demand E_n among narrow jobs (duration w ≤ 1/2), or 0 if none. -/
noncomputable def demandStripNarrowMax (jobs : List DemandStripJob) : ℝ := jobs.foldr (fun j acc => if j.w ≤ 1 / 2 then max j.h acc else acc) 0
