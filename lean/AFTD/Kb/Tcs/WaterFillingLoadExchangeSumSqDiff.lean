import AFTD.Prelude

/-!
# water_filling_load_exchange_sum_sq_diff

Topic: approximation   Node: 905ff583c949

Provenance: helper lemma. arXiv:2611.30731, Proof of Theorem 1, line 229

For any real numbers Lh, Lk, and y, Lh^2 + Lk^2 - ((Lh + Lk - y)^2 + y^2) = 2 * (Lh - y) * (y - Lk).
-/

/-- Algebraic identity for the change in sum of squared loads when exchanging a job. -/
theorem water_filling_load_exchange_sum_sq_diff (Lh Lk y : ℝ) :
    Lh ^ 2 + Lk ^ 2 - ((Lh + Lk - y) ^ 2 + y ^ 2) = 2 * (Lh - y) * (y - Lk) := by
  ring
