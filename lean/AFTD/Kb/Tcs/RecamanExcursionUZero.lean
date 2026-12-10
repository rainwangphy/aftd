import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExcursionU
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# recaman_excursion_u_zero

Topic: combinatorics   Node: 17a5f469f954

Provenance: helper lemma. step towards recaman_one_height_one_sided_ratio_unbounded

The prefix-sum walk starts at 0: u 0 = 0.
-/

/-- The Recaman excursion walk starts at 0. -/
theorem recaman_excursion_u_zero (K : ℕ) : recaman_excursion_u K 0 = 0 := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [recaman_excursion_u] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
