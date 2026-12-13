import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.ChoreBundleCost
import AFTD.Kb.GameTheoryEconomics.ChoreEliminatedCost

/-!
# is_wef1_chore_allocation

Topic: fair_division   Node: c4910a412a7a

Provenance: formalization of a published result. Source: arXiv:2612.00556, Def. 1

Given natural numbers n and m, an allocation σ : Fin m → Fin n is weighted envy-free up to one chore (WEF1) for rational entitlements α : Fin n → ℚ and rational costs c : Fin n → Fin m → ℚ if for all agents i, k : Fin n, chore_eliminated_cost c i (bundle_of σ i) / α i ≤ chore_bundle_cost c i (bundle_of σ k) / α k.
-/

/-- An allocation of chores is weighted envy-free up to one chore (WEF1) if every agent's eliminated bundle cost scaled by entitlement is at most any other agent's bundle cost scaled by entitlement. -/
def is_wef1_chore_allocation {n m : ℕ} (α : Fin n → ℚ) (c : Fin n → Fin m → ℚ) (σ : Fin m → Fin n) : Prop := ∀ i k : Fin n, chore_eliminated_cost c i (bundle_of σ i) / α i ≤ chore_bundle_cost c i (bundle_of σ k) / α k
