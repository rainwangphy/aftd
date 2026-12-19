import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart
import AFTD.Kb.Tcs.HermiteMapDerivativeSucc
import AFTD.Kb.Tcs.HermiteMapThreeTerm
import AFTD.Kb.Tcs.HermiteMapEvalNeg
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartNonneg
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLeHalfAdd
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallUpperAsymptoticFirstPlateau
import AFTD.Kb.Tcs.HermiteMapIsRootNeg
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallUpperAsymptotic
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLowerAsymptotic

/-!
# prior_blind_uniform_contention_four_order_plateaus

Topic: online_algorithms   Node: cfbcd1fb2e22

Provenance: original. Related work: OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For every fixed integer t at least 3, as the integer capacity k tends to infinity, sqrt(k) times one minus the prior-blind uniform contention value tends to the sum of the positive nodes times their weights in standard-normal quadrature of order 2 floor((t+1)/4). Here the value is the supremum of c in [0,1] such that for every n at least k and all x_i in [0,1] summing to at most k, there is a randomized selector on active sets, fixed before the law, which always returns at most k active items and selects every item with positive marginal with conditional probability at least c for every t-wise independent law with the specified marginals. For each integer r at least one, the positive-part coefficient of the order 2(r+1) normal quadrature is strictly smaller than that of order 2r.
-/

open Filter

theorem prior_blind_uniform_contention_four_order_plateaus :
    (∀ t : ℕ, 3 ≤ t →
      Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)*(1-prior_blind_uniform_contention_value t k))
        Filter.atTop (nhds (even_normal_quadrature_positive_part ((t+1)/4)))) ∧
    ∀ r : ℕ, 1 ≤ r → even_normal_quadrature_positive_part (r+1)<even_normal_quadrature_positive_part r := by
  refine ⟨fun t ht => tendsto_order.2 ⟨?_,?_⟩, even_normal_quadrature_positive_part_strict_antitone⟩
  · intro b hb
    obtain ⟨m,bm,mq⟩ := exists_between hb
    filter_upwards [prior_blind_uniform_contention_shortfall_lower_asymptotic t ht _ (sub_pos.mpr mq)]
      with k hk
    rw [sub_sub_cancel] at hk
    exact bm.trans_le hk
  · intro b hb
    obtain ⟨m,qm,mb⟩ := exists_between hb
    filter_upwards [prior_blind_uniform_contention_shortfall_upper_asymptotic t ht _ (sub_pos.mpr qm)]
      with k hk
    rw [add_sub_cancel] at hk
    exact hk.trans_lt mb
