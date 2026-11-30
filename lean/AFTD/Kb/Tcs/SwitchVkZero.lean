import AFTD.Prelude
import AFTD.Kb.Tcs.SwitchVk
import AFTD.Kb.Tcs.SwitchQk
import AFTD.Kb.Tcs.WeightedMaxCutLinearCombination

/-!
# switch_vk_zero

Topic: learning   Node: 50e501cd4b5a

Provenance: helper lemma. arXiv:2611.28727 Sec. 1.1

For every natural number k, switch_vk k 0 equals 0.
-/

/-- The threshold inverse v_k(0) equals 0 for any switch budget k. -/
theorem switch_vk_zero (k : ℕ) : switch_vk k 0 = 0 := by first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination | (simp only [switch_vk] at *; first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination)
