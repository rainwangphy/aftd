import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_dd_step

Topic: combinatorics   Node: 2ddab8a78e6b

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

For strictly increasing nodes through index p, multiplying a divided difference of positive order by the gap between the extreme nodes gives the difference of the two overlapping divided differences of order one less.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_dd_step (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j) (f : ℕ → ℝ)
    (i n : ℕ) (h : i + n + 1 ≤ p) :
    op3583_dd x (n+1) i f * (x (i+n+1) - x i) =
      op3583_dd x n (i+1) f - op3583_dd x n i f := by
  change (x (i+n+1) - x i)⁻¹ * (_ - _) * _ = _
  rw [mul_comm _ (x (i+n+1)-x i), ← mul_assoc, mul_inv_cancel₀
    (sub_pos.mpr (hx _ _ (by omega) h)).ne', one_mul]
  rfl
