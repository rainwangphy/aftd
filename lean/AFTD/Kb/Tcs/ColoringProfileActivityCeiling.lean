import AFTD.Prelude

/-!
# coloring_profile_activity_ceiling

Topic: information   Node: 772d1bff5e96

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

When n≥1 and b+2(n−1)≤m are natural-number constraints and z is positive, nz≤(mz−(b−2)z)/2 over the reals.
-/

theorem coloring_profile_activity_ceiling {b m n : ℕ} {z : ℝ}
    (hn : 1 ≤ n) (hz : 0 < z) (hm : b + 2*(n-1) ≤ m) :
    (n : ℝ)*z ≤ ((m : ℝ)*z - ((b : ℝ)-2)*z)/2 := by
  have h : b+2*n ≤ m+2 := by omega
  have hr : (b : ℝ)+2*n ≤ m+2 := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hr hz.le]
