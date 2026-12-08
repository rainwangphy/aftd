import AFTD.Prelude
import AFTD.Kb.Tcs.CycleRankCoreOrder

/-!
# cycle_rank_core_order_ge_nine

Topic: graphs   Node: 114d15b5b12b

Provenance: helper lemma. OP-3187; arXiv:2611.34295

For any natural number k ≥ 25, the minimal core order cycle_rank_core_order k is at least 9.
-/

/-- For k ≥ 25, the minimal core order is at least 9. -/
lemma cycle_rank_core_order_ge_nine (k : ℕ) (hk : 25 ≤ k) :
    9 ≤ cycle_rank_core_order k := by
  have hspec : k ≤ (cycle_rank_core_order k - 1) * (cycle_rank_core_order k - 2) / 2 := by
    have h := Nat.find_spec (p := fun p => k ≤ (p - 1) * (p - 2) / 2)
    exact h _
  by_contra! hlt
  generalize hp : cycle_rank_core_order k = p at hspec hlt
  interval_cases p <;> omega
