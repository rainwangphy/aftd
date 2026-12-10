import AFTD.Prelude
import AFTD.Kb.Tcs.SingleMachineStartTime

/-!
# single_machine_completion_time

Topic: combinatorics   Node: decd9cf5b53a

Provenance: formalization of a published result. Source: arXiv:2612.10978, Section 3.1 & Lemma 3.2 -- NP-Completeness of the Airplane Refueling Problem

For a finite type of jobs J equipped with a linear order and processing times c : J → ℝ, the completion time of job j in a schedule without idle time is defined as single_machine_start_time c j + c j, which is the sum of processing times of all jobs strictly preceding j in the linear order plus c j.
-/

/-- Completion time of job j in a single-machine schedule without idle time, defined as single_machine_start_time c j + c j. -/
noncomputable def single_machine_completion_time {J : Type*} [Fintype J] [LinearOrder J]
    (c : J → ℝ) (j : J) : ℝ := single_machine_start_time c j + c j
