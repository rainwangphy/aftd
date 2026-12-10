import AFTD.Prelude

/-!
# single_machine_schedule_I1

Topic: combinatorics   Node: 235a6795fb59

Provenance: formalization of a published result. Source: arXiv:2612.10978, Eq. (7) -- NP-Completeness of the Airplane Refueling Problem

For a finite type of jobs J with processing times c : J → ℝ, the first order-independent scheduling quantity single_machine_schedule_I1 c is defined as (W^2 - ∑_{j ∈ J} c_j^2) / 2, where W = ∑_{j ∈ J} c_j.
-/

/-- The first order-independent schedule quantity I_1 = (W^2 - ∑_j c_j^2) / 2 where W = ∑_j c_j. -/
noncomputable def single_machine_schedule_I1 {J : Type*} [Fintype J] (c : J → ℝ) : ℝ := let W := ∑ j : J, c j
  (W ^ 2 - ∑ j : J, c j ^ 2) / 2
