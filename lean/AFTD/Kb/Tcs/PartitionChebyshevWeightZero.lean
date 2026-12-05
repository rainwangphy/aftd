import AFTD.Prelude
import AFTD.Kb.Tcs.PartitionChebyshevWeight
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# partition_chebyshev_weight_zero

Topic: combinatorics   Node: 2cae79e94fb7

Provenance: helper lemma. arXiv:2612.01900 Lemma 2.1

The Chebyshev weight polynomial C_0(β) is equal to 1.
-/

/-- The Chebyshev weight polynomial C_0(β) is 1. -/
theorem partition_chebyshev_weight_zero : partition_chebyshev_weight 0 = 1 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [partition_chebyshev_weight] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
