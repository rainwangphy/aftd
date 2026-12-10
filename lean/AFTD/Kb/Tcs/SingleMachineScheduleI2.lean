import AFTD.Prelude

/-!
# single_machine_schedule_I2

Topic: combinatorics   Node: ee95ec10d595

Provenance: formalization of a published result. Source: arXiv:2612.10978, Eq. (7) -- NP-Completeness of the Airplane Refueling Problem

For a finite type of jobs J with processing times c : J → ℝ, the second order-independent scheduling quantity single_machine_schedule_I2 c is defined as (W^3 - ∑_{j ∈ J} c_j^3) / 3, where W = ∑_{j ∈ J} c_j.
-/

/-- The second order-independent schedule quantity I_2 = (W^3 - ∑_j c_j^3) / 3 where W = ∑_j c_j. -/
noncomputable def single_machine_schedule_I2 {J : Type*} [Fintype J] (c : J → ℝ) : ℝ := let W := ∑ j : J, c j
  (W ^ 3 - ∑ j : J, c j ^ 3) / 3
