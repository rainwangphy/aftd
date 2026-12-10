import AFTD.Prelude
import AFTD.Kb.Tcs.SingleMachineStartTime
import AFTD.Kb.Tcs.SingleMachineCompletionTime
import AFTD.Kb.Tcs.SingleMachineScheduleI1
import AFTD.Kb.Tcs.SingleMachineScheduleI2
import AFTD.Kb.Tcs.SingleMachineScheduleI3
import AFTD.Kb.Tcs.SingleMachineScheduleSumIdentityTwo
import AFTD.Kb.Tcs.SingleMachineScheduleSumIdentityThree
import AFTD.Kb.Tcs.SingleMachineScheduleSumIdentityOne

/-!
# single_machine_schedule_sum_identities

Topic: combinatorics   Node: 15e3437e9e9c

Provenance: formalization of a published result. Source: arXiv:2612.10978, Lemma 3.2 (NP-Completeness of the Airplane Refueling Problem)

For a finite set of jobs J with a linear order and positive processing times c : J → ℝ, the three order-independent sum identities hold: (1) ∑_{j ∈ J} c j * single_machine_start_time c j = single_machine_schedule_I1 c; (2) ∑_{j ∈ J} c j * single_machine_start_time c j * single_machine_completion_time c j = single_machine_schedule_I2 c; and (3) ∑_{j ∈ J} c j * single_machine_start_time c j * (single_machine_completion_time c j)^2 = single_machine_schedule_I3 c + (1 / 2 : ℝ) * ∑ j : J, (c j)^2 * (single_machine_start_time c j)^2.
-/

/-- Lemma 3.2: Order-independent sum identities for single-machine schedules. -/
theorem single_machine_schedule_sum_identities
    {J : Type*} [Fintype J] [LinearOrder J] (c : J → ℝ) (hc : ∀ j, 0 < c j) :
    (∑ j : J, c j * single_machine_start_time c j = single_machine_schedule_I1 c) ∧
    (∑ j : J, c j * single_machine_start_time c j * single_machine_completion_time c j =
      single_machine_schedule_I2 c) ∧
    (∑ j : J, c j * single_machine_start_time c j * (single_machine_completion_time c j) ^ 2 =
      single_machine_schedule_I3 c + (1 / 2 : ℝ) * ∑ j : J, (c j) ^ 2 * (single_machine_start_time c j) ^ 2) := by
  exact ⟨single_machine_schedule_sum_identity_one c,
         single_machine_schedule_sum_identity_two c hc,
         single_machine_schedule_sum_identity_three c hc⟩
