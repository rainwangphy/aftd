import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTriplingBaseBound
import AFTD.Kb.Tcs.PinwheelTriplingFenceStep
import AFTD.Kb.Tcs.PinwheelTriplingPeriods

/-!
# pinwheel_tripling_run_bound

Topic: combinatorics   Node: 3e28f951648e

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

For the tripling periods at depth r on any time line with possibly untracked symbols, a run of tracked symbols has length at most L=6·3^r. The two forbidden patterns with lengths L and L−1 also persist.
-/

theorem pinwheel_tripling_run_bound (r : ℕ) (f : ℕ → ℕ)
    (ok : WheelCap.Safe (pinwheel_tripling_periods r) f) :
    WheelCap.Fence (fun t => f t < 4+r) (6 * 3 ^ r) := by
  induction r with
  | zero => exact pinwheel_tripling_base_bound f ok
  | succ r ih =>
    let a := pinwheel_tripling_periods r
    let L := 6 * 3^r
    have sn : pinwheel_tripling_periods (r+1) = Fin.snoc a (L+1) := rfl
    rw [sn] at ok
    have old : WheelCap.Safe a f := by
      intro i t u lt ht hu
      simpa only [Fin.snoc_castSucc] using ok i.castSucc t u lt ht hu
    have one : WheelCap.Spaced (fun t => f t < 4+r) (fun t => f t < 4+(r+1)) L := by
      intro i j lt hi ni hj nj
      have fi : f i = (Fin.last (4+r)).val := by simp only [Fin.val_last]; omega
      have fj : f j = (Fin.last (4+r)).val := by simp only [Fin.val_last]; omega
      simpa only [Fin.snoc_last] using ok (Fin.last _) i j lt fi fj
    have big : 4 ≤ L := by
      have : 0 < 3^r := by positivity
      unfold L
      omega
    rw [show 6 * 3 ^ (r+1) = 3*L by unfold L; ring]
    exact pinwheel_tripling_fence_step big (ih old) one
