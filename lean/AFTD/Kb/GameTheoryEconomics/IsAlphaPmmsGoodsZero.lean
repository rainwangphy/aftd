import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# is_alpha_pmms_goods_zero

Topic: fair_division   Node: 34d192b7a7b5

Provenance: helper lemma. arXiv:2612.06515, Def. 2.3

For any nonnegative additive valuations u on goods Fin m and agents Fin n, every allocation σ is 0-PMMS.
-/

/-- Every allocation is 0-PMMS under nonnegative additive valuations. -/
theorem is_alpha_pmms_goods_zero {m n : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (σ : Fin m → Fin n) : is_alpha_pmms_goods 0 u σ := by
  intro i j hij
  simp only [zero_mul]
  exact Finset.sum_nonneg (fun x _ => hu i x)
