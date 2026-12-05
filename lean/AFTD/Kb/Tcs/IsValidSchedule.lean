import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# isValidSchedule

Topic: online_algorithms   Node: 60f1752db13b

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 1.1

A schedule sched is valid for a list of jobs if the jobs in sched match jobs in order and every pair p in sched satisfies 0 ≤ p.2 and p.2 + p.1.w ≤ 1.
-/

/-- Validity predicate for an offline schedule of a list of jobs. -/
def isValidSchedule (jobs : List DemandStripJob) (sched : List (DemandStripJob × ℝ)) : Prop := sched.map Prod.fst = jobs ∧ ∀ p ∈ sched, 0 ≤ p.2 ∧ p.2 + p.1.w ≤ 1
