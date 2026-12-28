import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# is_order_type_homogeneous_pullback

Topic: combinatorics   Node: cf4ec174a101

Provenance: helper lemma. step towards op_4489_tolerance_additivity

Pulling back an order-type homogeneous configuration by an order-preserving embedding preserves order-type homogeneity.
-/

set_option maxHeartbeats 1200000

/-- Pulling back an order-type homogeneous configuration by an order-preserving embedding preserves order-type homogeneity. -/
theorem is_order_type_homogeneous_pullback (d n m : ℕ) (p : Fin n → (Fin d → ℝ))
    (hp : is_order_type_homogeneous d n p) (ι : Fin m ↪o Fin n) :
    is_order_type_homogeneous d m (p ∘ ι) := by
  rcases hp with hp|hp
  · exact Or.inl fun f => hp (f.trans ι)
  · exact Or.inr fun f => hp (f.trans ι)
