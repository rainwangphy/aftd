import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsTotal
import AFTD.Kb.GameTheoryEconomics.ChoresTotal
import AFTD.Kb.GameTheoryEconomics.ItemHistory

/-!
# online_allocation

Topic: fair_division   Node: c17fba835cd9

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

For an online algorithm alg taking known goods and chores totals and a history list to an agent in Fin n, and an instance v : Fin n → Fin m → ℝ, online_allocation alg v is the allocation assigning each item t : Fin m to alg applied to the exact goods total of v, the exact chores total of v, and item_history v t.
-/

/-- Allocation produced by an online algorithm with known totals. -/
def online_allocation {n m : ℕ} (alg : (Fin n → ℝ) → (Fin n → ℝ) → List (Fin n → ℝ) → Fin n)
    (v : Fin n → Fin m → ℝ) : Fin m → Fin n := fun t => alg (fun i => goods_total (v i) Finset.univ) (fun i => chores_total (v i) Finset.univ) (item_history v t)
