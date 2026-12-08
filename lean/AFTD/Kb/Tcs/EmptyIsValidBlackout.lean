import AFTD.Prelude
import AFTD.Kb.Tcs.IsValidBlackout
import AFTD.Kb.Tcs.IsGridRectangle
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# empty_is_valid_blackout

Topic: combinatorics   Node: 90d7e5d33cb7

Provenance: helper lemma. arXiv:2612.06440, Definition 3

The empty blackout is valid for any grid dimensions m and h.
-/

/-- The empty blackout on any grid is valid. -/
theorem empty_is_valid_blackout (m h : ℕ) : is_valid_blackout m h ∅ := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [is_valid_blackout] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
