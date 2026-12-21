import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeMoreThanBaseReduction
import AFTD.Kb.GameTheoryEconomics.EpmmsUpToFourExact
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods

/-!
# exact_epmms_at_most_seven_more_goods

Topic: fair_division   Node: e6f6e5eaab50

Provenance: original. Related work: OP-3130, arXiv:2612.06515 Section 6. Extends the n+6 bound of arXiv:2612.28336, Theorem 4.3, using a two-exception matching argument.

Every nonnegative additive instance with a positive number n of agents and at most n+7 indivisible goods admits an allocation satisfying exact epistemic pairwise maximin share fairness, without restrictions on rankings or on acceptance of singletons.
-/

set_option maxHeartbeats 2000000

theorem exact_epmms_at_most_seven_more_goods (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n+7)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  exact epmms_three_more_than_base_reduction 4 (by decide) epmms_up_to_four_exact
    n m hn (by omega) u hu
