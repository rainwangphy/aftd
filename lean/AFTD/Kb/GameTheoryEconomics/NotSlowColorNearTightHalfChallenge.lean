import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SumColorCostDegenerateOfHalfChallenge
import AFTD.Kb.GameTheoryEconomics.NotSumColorCostDegenerateSharp
import AFTD.Kb.GameTheoryEconomics.SumColorCostDegenerateThreeBlockCounterexample

/-!
# not_slow_color_near_tight_half_challenge

Topic: combinatorial_games   Node: 509b8fd11c1d

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

The proposed near-tight half-point challenge fails for some induced state of a 2-degenerate graph. The game on the full graph violates the consequence of the proposed challenge.
-/

open Finset in
theorem not_slow_color_near_tight_half_challenge :
    ∃ G : SimpleGraph (Fin 3 × Fin 12), simple_graph_is_degenerate G 2 ∧
      ¬ (∀ W D : Finset (Fin 3 × Fin 12), D ⊆ W → D.card ≤ 2 →
    2 * sumColorCost.aux G W.card W le_rfl ≤ (2+2)*W.card →
    (2+2)*W.card < 2 * sumColorCost.aux G W.card W le_rfl + D.card →
    ∃ P : Finset (Fin 3 × Fin 12) → ℕ, P W ≤ (2+2)*W.card ∧
    (∀ T ⊆ W, ∀ M ⊆ T, M.Nonempty →
      ∃ I : Finset (Fin 3 × Fin 12), I ⊆ M ∧ I.Nonempty ∧ G.IsIndepSet (I : Set (Fin 3 × Fin 12)) ∧
        2*M.card + P (T \ I) ≤ P T) ∧
    (∀ T ⊆ W, ∀ M ⊆ T,
      ∃ I : Finset (Fin 3 × Fin 12), I ⊆ M ∧ G.IsIndepSet (I : Set (Fin 3 × Fin 12)) ∧
        (if Disjoint I D then
          ∀ n : ℕ, ∀ h : (T \ I).card ≤ n,
            2*M.card + 2 * sumColorCost.aux G n (T \ I) h ≤ P T
         else 2*M.card + 1 + P (T \ I) ≤ P T))) := by
  obtain ⟨G,hk,_,gt⟩ := sum_color_cost_degenerate_three_block_counterexample
  exact ⟨G,hk,fun h => (not_le_of_gt gt) (sum_color_cost_degenerate_of_half_challenge G 2 hk h)⟩
