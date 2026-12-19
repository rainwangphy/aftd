import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# is_alpha_epmms_goods_antitone

Topic: fair_division   Node: 1f486a1bbba5

Provenance: helper lemma. arXiv:2612.28336 Def 2.1

If an allocation of goods to agents with nonnegative additive valuations is α-EPMMS, then it is also β-EPMMS for any 0 ≤ β ≤ α.
-/

/-- The α-EPMMS property is antitone in the approximation factor α for nonnegative valuations. -/
theorem is_alpha_epmms_goods_antitone {m n : ℕ} {α β : ℝ} (h0 : 0 ≤ β) (hβα : β ≤ α)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) (σ : Fin m → Fin n)
    (h : is_alpha_epmms_goods α u σ) :
    is_alpha_epmms_goods β u σ := by
  intro i
  rcases h i with ⟨C, hdisj, hcov, hineq⟩
  refine ⟨C, hdisj, hcov, ?_⟩
  intro j
  have hp : 0 ≤ pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j) := by
    unfold pairwise_maximin_share
    apply Real.iSup_nonneg
    intro T
    apply le_min
    · unfold additive_valuation
      exact Finset.sum_nonneg (by intro g _hg; exact hu i g)
    · unfold additive_valuation
      exact Finset.sum_nonneg (by intro g _hg; exact hu i g)
  calc
    β * pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j)
        ≤ α * pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j) :=
          mul_le_mul_of_nonneg_right hβα hp
    _ ≤ additive_valuation (u i) (bundle_of σ i) := hineq j
