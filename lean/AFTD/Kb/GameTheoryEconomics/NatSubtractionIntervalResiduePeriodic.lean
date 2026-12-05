import AFTD.Prelude
import AFTD.Kb.Tcs.PeriodicIntShiftEqOfLe

/-!
# nat_subtraction_interval_residue_periodic

Topic: combinatorial_games   Node: d2f9b2cdd8ba

Provenance: helper lemma. step towards op_3058_periodic_subtraction_defect_maximum

The residue-interval set {x : x mod p ≤ k} contains 0 and is p-periodic.
-/

/-- Sanity lemma for the extremal construction W = {x | x % p ≤ k}: it contains 0 and is p-periodic. -/
theorem nat_subtraction_interval_residue_periodic (p k : ℕ) :
    (0 : ℕ) ∈ {x : ℕ | x % p ≤ k} ∧ Function.Periodic (fun x => x ∈ {x : ℕ | x % p ≤ k}) p := by first | exact periodic_int_shift_eq_of_le | (apply periodic_int_shift_eq_of_le <;> assumption) | (apply periodic_int_shift_eq_of_le <;> simp_all) | simpa using periodic_int_shift_eq_of_le
