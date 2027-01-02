import AFTD.Prelude
import AFTD.Kb.Tcs.IsIntervalOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# linear_order_is_interval_order

Topic: combinatorics   Node: a2e2da53562f

Provenance: formalization of a published result. Source: folklore

Every linear order is an interval order.
-/

/-- Every linear order is an interval order. -/
theorem linear_order_is_interval_order {α : Type*} (L : LinearOrder α) :
    @is_interval_order α L.toPartialOrder := by
  let := L
  intro x y z w hxy hzw
  rcases lt_or_ge x w with hxw | hwx
  · exact Or.inl hxw
  · exact Or.inr (lt_trans (lt_of_lt_of_le hzw hwx) hxy)
