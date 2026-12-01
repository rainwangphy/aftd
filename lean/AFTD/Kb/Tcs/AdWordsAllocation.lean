import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance

/-!
# AdWordsAllocation

Topic: online_algorithms   Node: 26707de72c1e

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 1.1, 3.3

Given a decreasing AdWords instance I over n advertisers Fin n and T rounds Fin T, an AdWords allocation x is a map Fin T -> Fin n -> ℝ satisfying non-negativity (0 <= x t i), round demand bounds (∑ i, x t i <= I.d t), advertiser budget bounds (∑ t, x t i <= I.B i), and eligibility (0 < x t i -> i ∈ I.E t).
-/

/-- A valid allocation for an AdWords instance, respecting round demand, advertiser budgets, and eligibility. -/
structure AdWordsAllocation {n T : ℕ} (I : DecreasingAdWordsInstance n T) where
  x : Fin T → Fin n → ℝ
  nonneg : ∀ t i, 0 ≤ x t i
  demand_le : ∀ t, ∑ i, x t i ≤ I.d t
  budget_le : ∀ i, ∑ t, x t i ≤ I.B i
  eligible : ∀ t i, 0 < x t i → i ∈ I.E t
