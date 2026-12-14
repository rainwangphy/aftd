import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysErasedBinaryPowerContraction

/-!
# prior_blind_exponential_rate_zero

Topic: online_algorithms   Node: 4ceb7613cd98

Provenance: helper lemma. step towards prior_blind_contention_three_capacity_exponential_window

The rate function I(x) = (2+x) log((2+x+√(x(x+4)))/2) - √(x(x+4)) satisfies I(0) = 0.
-/

/-- The rate function I(x) in the contention exponential window vanishes at the origin x = 0. -/
theorem prior_blind_exponential_rate_zero :
    let I : ℝ → ℝ := fun x => (2 + x) * Real.log ((2 + x + Real.sqrt (x * (x + 4))) / 2) - Real.sqrt (x * (x + 4))
    I 0 = 0 := by first | exact jeffreys_erased_binary_power_contraction | (apply jeffreys_erased_binary_power_contraction <;> assumption) | (apply jeffreys_erased_binary_power_contraction <;> simp_all) | simpa using jeffreys_erased_binary_power_contraction
