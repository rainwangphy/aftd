import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenRotate
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# order_type_homogeneous_even_cycle

Topic: combinatorics   Node: 02d0364a77b9

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Every cyclic shift of an order-type homogeneous sequence of positive length remains order-type homogeneous in even dimension.
-/

set_option maxHeartbeats 1600000

/-- Every cyclic shift of an order-type homogeneous sequence of positive length remains order-type homogeneous in even dimension. -/
theorem order_type_homogeneous_even_cycle {d n : ℕ} (hd : Even d)
    (p : Fin (n+1) → Fin d → ℝ) (hp : is_order_type_homogeneous d (n+1) p)
    (k : Fin (n+1)) : is_order_type_homogeneous d (n+1) (p ∘ finCycle k) := by
  have h (a : ℕ) : is_order_type_homogeneous d (n+1) (p ∘ (finRotate (n+1))^[a]) := by
    induction a with
    | zero => exact hp
    | succ a ih =>
      rw [Function.iterate_succ]
      exact order_type_homogeneous_even_rotate hd _ ih
  change is_order_type_homogeneous d (n+1) (p ∘ (⇑(finCycle k)))
  rw [finCycle_eq_finRotate_iterate]
  exact h _
