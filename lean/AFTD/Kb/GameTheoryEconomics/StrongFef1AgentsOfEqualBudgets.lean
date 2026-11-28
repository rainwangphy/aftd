import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsStrongFef1Agents
import AFTD.Kb.GameTheoryEconomics.IsFef1Agents
import AFTD.Kb.GameTheoryEconomics.IsBudgetFeasible
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# strong_fef1_agents_of_equal_budgets

Topic: fair_division   Node: 610bea999a12

Provenance: formalization of a published result. Source: arXiv:2611.34488 Sec. 4.2

For item values v : Fin n → Fin m → ℝ with ∀ i g, 0 ≤ v i g, item sizes s : Fin m → ℝ, and budgets B : Fin n → ℝ, if a budget-feasible allocation A : Fin n → Finset (Fin m) satisfies FEF1 between agents (is_fef1_agents s B v A), and every agent's budget is at least every other agent's budget (∀ i j, B j ≤ B i), then A satisfies strong FEF1 between agents (is_strong_fef1_agents s B v A).
-/

-- no helpers

/-- Under budget constraints where each agent's budget is at least every other agent's budget, FEF1 between agents implies strong FEF1 between agents. -/
theorem strong_fef1_agents_of_equal_budgets {m n : ℕ}
    (s : Fin m → ℝ) (B : Fin n → ℝ) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 ≤ v i g)
    (A : Fin n → Finset (Fin m)) (hfeas : is_budget_feasible s B A)
    (heq : ∀ i j : Fin n, B j ≤ B i)
    (hfef1 : is_fef1_agents s B v A) :
    is_strong_fef1_agents s B v A := by
  intro i j hij hne
  obtain ⟨g, hg, hle⟩ := hfef1 i j hij (A j) (subset_refl _) hne
    ((hfeas.2 j).trans (heq i j))
  refine ⟨g, hg, fun T hT _ => le_trans ?_ hle⟩
  unfold additive_valuation
  exact Finset.sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => hv i x)
