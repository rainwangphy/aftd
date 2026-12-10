import AFTD.Prelude

/-!
# single_machine_schedule_I3

Topic: combinatorics   Node: 608d6d88ed97

Provenance: formalization of a published result. Source: arXiv:2612.10978, Eq. (7) -- NP-Completeness of the Airplane Refueling Problem

For a finite type of jobs J with processing times c : J → ℝ, the third order-independent scheduling quantity single_machine_schedule_I3 c is defined as (W^4 - ∑_{j ∈ J} c_j^4) / 4, where W = ∑_{j ∈ J} c_j.
-/

/-- The third order-independent schedule quantity I_3 = (W^4 - ∑_j c_j^4) / 4 where W = ∑_j c_j. -/
noncomputable def single_machine_schedule_I3 {J : Type*} [Fintype J] (c : J → ℝ) : ℝ := let W := ∑ j : J, c j
  (W ^ 4 - ∑ j : J, c j ^ 4) / 4
