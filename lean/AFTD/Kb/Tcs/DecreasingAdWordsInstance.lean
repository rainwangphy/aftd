import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# DecreasingAdWordsInstance

Topic: online_algorithms   Node: 6387ffe9345d

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given natural numbers n and T, a decreasing instance of Online AdWords with Hard Budgets over n advertisers indexed by Fin n and T rounds indexed by Fin T consists of budgets B : Fin n -> ℝ with B_i > 0 for all i, demands d : Fin T -> ℝ with d_t >= 0 for all t, and an antitone family of eligible advertiser sets E : Fin T -> Finset (Fin n) satisfying E t_2 ⊆ E t_1 whenever t_1 <= t_2.
-/

/-- A decreasing instance of Online AdWords with Hard Budgets, where eligible advertiser sets shrink over rounds. -/
structure DecreasingAdWordsInstance (n T : ℕ) where
  B : Fin n → ℝ
  B_pos : ∀ i, 0 < B i
  d : Fin T → ℝ
  d_nonneg : ∀ t, 0 ≤ d t
  E : Fin T → Finset (Fin n)
  E_anti : Antitone E
