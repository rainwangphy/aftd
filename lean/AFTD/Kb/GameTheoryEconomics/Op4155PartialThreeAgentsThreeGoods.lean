import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.Op4155PartialGoodsLeAgents

/-!
# op_4155_partial_three_agents_three_goods

Topic: fair_division   Node: b9f914218119

Provenance: helper lemma. arXiv:2612.28336, Epistemic Pairwise Maximin Share: Four Agents and Beyond

For three agents and at most three indivisible goods, every profile of nonnegative additive valuations u admits an allocation σ where two prescribed distinct agents p and q satisfy actual pairwise maximin share fairness and the remaining agent satisfies epistemic pairwise maximin share fairness.
-/

/-- For three agents and at most three goods, there exists an allocation with actual PMMS for p and q and EPMMS for the third agent. -/
theorem op_4155_partial_three_agents_three_goods (m : ℕ) (hm : m ≤ 3)
    (u : Fin 3 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) (p q : Fin 3) (hpq : p ≠ q) :
    ∃ σ : Fin m → Fin 3,
      (∀ j : Fin 3, j ≠ p →
        pairwise_maximin_share (additive_valuation (u p)) (bundle_of σ p ∪ bundle_of σ j) ≤
          additive_valuation (u p) (bundle_of σ p)) ∧
      (∀ j : Fin 3, j ≠ q →
        pairwise_maximin_share (additive_valuation (u q)) (bundle_of σ q ∪ bundle_of σ j) ≤
          additive_valuation (u q) (bundle_of σ q)) ∧
      ∀ i : Fin 3, i ≠ p → i ≠ q →
        ∃ C : Fin 2 → Finset (Fin m),
          (∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂)) ∧
          Finset.univ.biUnion C = Finset.univ \ bundle_of σ i ∧
          ∀ j : Fin 2,
            pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j) ≤
              additive_valuation (u i) (bundle_of σ i) :=
  op_4155_partial_goods_le_agents 3 m le_rfl hm u hu p q hpq
