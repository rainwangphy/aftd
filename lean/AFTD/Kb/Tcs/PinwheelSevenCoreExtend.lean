import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverMergePartialAndIndexedSchedule
import AFTD.Kb.Tcs.PinwheelSevenSlotCoreSchedule
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_seven_core_extend

Topic: algorithms   Node: 033947a93b8f

Provenance: helper lemma. Helper for OP-2742, based on the seven-slot pattern in arXiv:2612.00099 Section 6.

If the remaining agents can cover compressed periods ceil(b_i/7), then adjoining agents with periods 3, 5, 5, 5 gives a covering schedule at the original periods.
-/

theorem pinwheel_seven_core_extend {n : ℕ} (b : Fin n → ℕ)
    (hfold : pinwheel_cover_schedulable (fun i => (b i + 6) / 7)) :
    pinwheel_cover_schedulable (Fin.append (![3,5,5,5] : Fin 4 → ℕ) b) := by
  obtain ⟨s,hnone,hsep⟩ := pinwheel_seven_slot_core_schedule
  refine pinwheel_cover_merge_partial_and_indexed_schedule
    (![3,5,5,5] : Fin 4 → ℕ) (fun i => (b i+6)/7) b (fun j => 7*j)
    (by intro j l hjl; change 7*j < 7*l; omega) s hnone hsep ?_ hfold
  intro i j l hjl hq
  have hh : b i ≤ 7*((b i+6)/7) := by omega
  have hm := Nat.mul_le_mul_left 7 hq
  omega
