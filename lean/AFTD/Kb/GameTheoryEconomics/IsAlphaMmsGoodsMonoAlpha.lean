import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare

/-!
# is_alpha_mms_goods_mono_alpha

Topic: fair_division   Node: 4545e7d60c9d

Provenance: helper lemma. folklore

For any number of goods and agents, if each agent's maximin share is nonnegative, then an allocation that is α-MMS is also α'-MMS for every α' ≤ α.
-/

/-- If an allocation is α-MMS for goods and each agent's maximin share is nonnegative, then it is also α'-MMS for any α' ≤ α. -/
theorem is_alpha_mms_goods_mono_alpha {m n : ℕ} {α α' : ℝ} (hα : α' ≤ α) {u : Fin n → Fin m → ℝ} (hmms : ∀ i, 0 ≤ maximin_share (additive_valuation (u i)) n) {σ : Fin m → Fin n} (h : is_alpha_mms_goods α u σ) : is_alpha_mms_goods α' u σ := by
  intro i
  exact le_trans (mul_le_mul_of_nonneg_right hα (hmms i)) (h i)
