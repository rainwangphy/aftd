import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSimplexLower
import AFTD.Kb.Tcs.AlternatingTverbergHellyExact
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_helly_transfer

Topic: combinatorics   Node: 16a3e8c83a47

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

If additivity at t holds for m = d+1 ≥ 2 classes in dimension d, it holds at t for every r ≥ m in the same dimension.
-/

set_option maxHeartbeats 1200000

/-- If additivity at t holds for m = d+1 ≥ 2 classes in dimension d, it holds at t for every r ≥ m in the same dimension. -/
theorem alternating_tverberg_helly_transfer {d r m : ℕ} (hd : m = d+1) (hm : 2 ≤ m)
    (hr : m ≤ r) (t : ℕ)
    (h : alternating_tverberg_number d m t = alternating_tverberg_number d m 0 + m*t) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  have hpos := alternating_tverberg_simplex_lower (t := 0) hd hm
  rw [alternating_tverberg_helly_exact hd hm hr t,alternating_tverberg_helly_exact hd hm hr 0,h]
  rw [show alternating_tverberg_number d m 0 + m*t - 1 =
          alternating_tverberg_number d m 0 - 1 + m*t by omega,
      Nat.add_mul_div_left _ _ (by omega : 0 < m)]
  have he : r*t = m*t + t*(r-m) := by
    rw [Nat.mul_comm t, ← Nat.add_mul, Nat.add_sub_of_le hr]
  rw [he]
  ring
