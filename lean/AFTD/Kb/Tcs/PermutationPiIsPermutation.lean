import AFTD.Prelude
import AFTD.Kb.Tcs.IsPermutationOf
import AFTD.Kb.Tcs.PermutationPi
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# permutation_pi_is_permutation

Topic: combinatorics   Node: 65f29b8abbdd

Provenance: helper lemma. arXiv:2612.40442:112

The list permutation_pi is a permutation of the set {1, ..., 14}.
-/

/-- The list permutation_pi is a permutation of {1, ..., 14}. -/
theorem permutation_pi_is_permutation : is_permutation_of permutation_pi 14 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [is_permutation_of, permutation_pi] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
