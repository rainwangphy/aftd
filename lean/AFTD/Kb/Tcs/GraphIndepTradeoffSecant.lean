import AFTD.Prelude

/-!
# graph_indep_tradeoff_secant

Topic: graphs   Node: 40cbbf82dbb8

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

For positive real a ≤ b, b/(exp b − 1) ≤ a/(exp a − 1).
-/

theorem graph_indep_tradeoff_secant {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b / (Real.exp b - 1) ≤ a / (Real.exp a - 1) := by
  rcases hab.eq_or_lt with h|h
  · rw [h]
  have h1 := convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ a)
    (Set.mem_univ b) ha.ne' (ha.trans h).ne' h.le
  simp only [Real.exp_zero,sub_zero] at h1
  have he : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hf : 0 < Real.exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (ha.trans h))
  rw [div_le_div_iff₀ ha (ha.trans h)] at h1
  rw [div_le_div_iff₀ hf he]
  linarith only [h1]
