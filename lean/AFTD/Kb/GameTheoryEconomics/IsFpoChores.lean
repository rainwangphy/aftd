import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ChoreBundleCost

/-!
# is_fpo_chores

Topic: fair_division   Node: 0fffd32fcf2c

Provenance: formalization of a published result. Source: arXiv:2612.00556, Def. 2

Given natural numbers n and m, an allocation σ : Fin m → Fin n is fractionally Pareto optimal (fPO) for rational chore costs c : Fin n → Fin m → ℚ if there is no fractional allocation x : Fin n → Fin m → ℚ with non-negative entries summing to 1 for each chore, such that each agent's cost ∑_{j} c(i, j) * x(i, j) is at most chore_bundle_cost c i (bundle_of σ i), with strict inequality for at least one agent.
-/

/-- An allocation is fractionally Pareto optimal (fPO) if no fractional assignment weakly decreases every agent's chore cost and strictly decreases at least one agent's chore cost. -/
def is_fpo_chores {n m : ℕ} (c : Fin n → Fin m → ℚ) (σ : Fin m → Fin n) : Prop := ¬ ∃ x : Fin n → Fin m → ℚ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧ (∀ i, (∑ j, c i j * x i j) ≤ chore_bundle_cost c i (bundle_of σ i)) ∧ (∃ i, (∑ j, c i j * x i j) < chore_bundle_cost c i (bundle_of σ i))
