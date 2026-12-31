import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoversOfLe
import AFTD.Kb.Tcs.PinwheelTriplingCovers
import AFTD.Kb.Tcs.PinwheelTriplingCoversLe
import AFTD.Kb.Tcs.PinwheelTriplingPeriods
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_tripling_exact_lifetime

Topic: combinatorics   Node: d6ebdb2ffdf7

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

For every r≥0, the 4+r agents with periods (3,5,6,6) followed by 1+6·3^i for 0≤i<r cover n slots exactly when n≤6·3^r.
-/

theorem pinwheel_tripling_exact_lifetime (r n : ℕ) :
    pinwheel_covers (pinwheel_tripling_periods r) n ↔ n ≤ 6 * 3 ^ r := by
    exact ⟨fun h => pinwheel_tripling_covers_le h,
      fun h => pinwheel_covers_of_le _ (pinwheel_tripling_covers r) h⟩
