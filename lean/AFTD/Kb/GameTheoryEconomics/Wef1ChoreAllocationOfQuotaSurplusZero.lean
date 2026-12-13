import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.QuotaSurplus
import AFTD.Kb.GameTheoryEconomics.ChoreEliminatedCostOfCardLeOne
import AFTD.Kb.GameTheoryEconomics.IsWef1ChoreAllocation
import AFTD.Kb.GameTheoryEconomics.ChoreBundleCost
import AFTD.Kb.GameTheoryEconomics.ChoreEliminatedCost

/-!
# wef1_chore_allocation_of_quota_surplus_zero

Topic: fair_division   Node: 854f587f4109

Provenance: helper lemma. arXiv:2612.00556, Sec. 4.1

For any natural numbers n and m, positive rational entitlements α : Fin n → ℚ, non-negative rational costs c : Fin n → Fin m → ℚ, and quota vector q : Fin n → ℕ with quota_surplus q = 0, every allocation σ : Fin m → Fin n satisfying (bundle_of σ i).card = q i for all i is weighted envy-free up to one chore (WEF1).
-/

/-- When the quota surplus S(q) is zero, every quota-respecting chore allocation is automatically WEF1. -/
theorem wef1_chore_allocation_of_quota_surplus_zero {n m : ℕ}
    (α : Fin n → ℚ) (c : Fin n → Fin m → ℚ) (q : Fin n → ℕ)
    (hS : quota_surplus q = 0) (hα : ∀ i, 0 < α i) (hc : ∀ i j, 0 ≤ c i j)
    (σ : Fin m → Fin n) (hq : ∀ i, (bundle_of σ i).card = q i) :
    is_wef1_chore_allocation α c σ := by
  intro i k
  have hqi : q i ≤ 1 := by
    have h1 : q i - 1 = 0 := by
      have h := (Finset.sum_eq_zero_iff.mp hS) i (Finset.mem_univ i)
      simpa using h
    omega
  have hcard : (bundle_of σ i).card ≤ 1 := by rw [hq]; exact hqi
  rw [chore_eliminated_cost_of_card_le_one c i _ hcard, zero_div]
  exact div_nonneg (Finset.sum_nonneg (fun j _ => hc i j)) (le_of_lt (hα k))
