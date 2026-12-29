import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSingleBad
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneTriplesOfSingleBad
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# balanced_ef_one_one_triples

Topic: fair_division   Node: 72ec56256908

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Combine the proposal construction on pairs with the earlier degree reduction balanced_ef_one_one_triples_of_single_bad.

For any positive number n of agents with arbitrary heterogeneous real-valued set functions on 3n items there is a complete assignment giving everyone exactly three items. In each ordered comparison one may remove at most one item on each side to eliminate envy.
-/

theorem balanced_ef_one_one_triples (n : ℕ) (hn : 0 < n)
    (u : Fin n → Finset (Fin (3*n)) → ℝ) :
    ∃ σ : Fin (3*n) → Fin n,
      (∀ i, (bundle_of σ i).card = 3) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        u i (bundle_of σ j \ Y) ≤ u i (bundle_of σ i \ X) := balanced_ef_one_one_triples_of_single_bad n hn (balanced_pair_single_bad n hn) u
