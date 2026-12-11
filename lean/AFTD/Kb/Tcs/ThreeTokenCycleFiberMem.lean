import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeTokenCycleFiber
import AFTD.Kb.GameTheoryEconomics.ThreeSubsetSumTenOrElevenPairBalanced

/-!
# three_token_cycle_fiber_mem

Topic: graphs   Node: 24fb3af68cc9

Provenance: helper lemma. step towards odd_cycle_three_token_independence_conjecture

A 3-token t lies in the fiber over s if and only if the coordinate sum of t is s in ZMod n.
-/

/-- Membership in the sum-fiber is exactly having coordinate sum s. -/
theorem three_token_cycle_fiber_mem (n : ℕ) (s : ZMod n) (t : {t : Finset (Fin n) // t.card = 3}) : t ∈ three_token_cycle_fiber n s ↔ t.val.sum (fun i => (i : ZMod n)) = s := by first | exact three_subset_sum_ten_or_eleven_pair_balanced | (apply three_subset_sum_ten_or_eleven_pair_balanced <;> assumption) | (apply three_subset_sum_ten_or_eleven_pair_balanced <;> simp_all) | simpa using three_subset_sum_ten_or_eleven_pair_balanced | (simp only [three_token_cycle_fiber] at *; first | exact three_subset_sum_ten_or_eleven_pair_balanced | (apply three_subset_sum_ten_or_eleven_pair_balanced <;> assumption) | (apply three_subset_sum_ten_or_eleven_pair_balanced <;> simp_all) | simpa using three_subset_sum_ten_or_eleven_pair_balanced)
