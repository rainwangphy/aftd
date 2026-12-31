import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTriplingPeriods

/-!
# pinwheel_tripling_positive

Topic: combinatorics   Node: 66e2bd90fa0a

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

All periods of the tripling team are positive.
-/

theorem pinwheel_tripling_positive (r : ℕ) (i : Fin (4+r)) :
    0 < pinwheel_tripling_periods r i := by
  induction r with
  | zero => exact (by decide : ∀ j, 0 < pinwheel_tripling_periods 0 j) i
  | succ r ih =>
    rw [show pinwheel_tripling_periods (r+1) =
        Fin.snoc (pinwheel_tripling_periods r) (6*3^r + 1) by rfl]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; omega
    · rw [Fin.snoc_castSucc]; exact ih j
