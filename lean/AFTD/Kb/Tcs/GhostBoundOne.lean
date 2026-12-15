import AFTD.Prelude
import AFTD.Kb.Tcs.GhostBound
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# ghost_bound_one

Topic: combinatorics   Node: 9843de85a02a

Provenance: helper lemma. arXiv:2612.18349, Theorem 1.1

ghost_bound 1 = 1.
-/

/-- Sanity check: the ghost bound F(1) for a single target is 1. -/
theorem ghost_bound_one : ghost_bound 1 = 1 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [ghost_bound] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
