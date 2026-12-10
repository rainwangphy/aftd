import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# single_machine_start_time

Topic: combinatorics   Node: ade7d7c49608

Provenance: formalization of a published result. Source: arXiv:2612.10978, Section 3.1 & Lemma 3.2 -- NP-Completeness of the Airplane Refueling Problem

For a finite set of jobs J equipped with a linear order and processing times c : J → ℝ, the start time s_j of job j is the sum of processing times of all jobs preceding j in the order, ∑_{k < j} c_k.
-/

/-- Start time of job j in a single-machine schedule with no idle time, defined as the sum of lengths of jobs preceding j. -/
noncomputable def single_machine_start_time {J : Type*} [Fintype J] [LinearOrder J]
    (c : J → ℝ) (j : J) : ℝ := ∑ k ∈ Finset.univ.filter (· < j), c k
