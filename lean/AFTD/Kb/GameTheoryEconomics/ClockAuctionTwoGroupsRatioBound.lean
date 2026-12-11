import AFTD.Prelude

/-!
# clock_auction_two_groups_ratio_bound

Topic: mechanism_design   Node: 154f39f36ecf

Provenance: helper lemma. arXiv:2612.15114 Section 6

If the social welfare is at most K and the value of group G₁ is K * Hm with Hm > 0, then the social welfare is at most max(v(G₁), v(G₂)) / Hm.
-/

/-- Arithmetic inequality bounding auction welfare by benchmark welfare over harmonic factor. -/
theorem clock_auction_two_groups_ratio_bound (SW K Hm vG₁ vG₂ : ℝ) (hHm : 0 < Hm) (hSW : SW ≤ K) (hvG₁ : vG₁ = K * Hm) : SW ≤ max vG₁ vG₂ / Hm := by
  have hK : K = vG₁ / Hm := by
    rw [hvG₁, mul_div_cancel_right₀ K (ne_of_gt hHm)]
  have h1 : vG₁ ≤ max vG₁ vG₂ := le_max_left vG₁ vG₂
  have h2 : vG₁ / Hm ≤ max vG₁ vG₂ / Hm := div_le_div_of_nonneg_right h1 (le_of_lt hHm)
  linarith
