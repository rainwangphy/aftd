import AFTD.Prelude

/-!
# op309_near_extremal_p3_upper_arithmetic

Topic: graphs   Node: fb5c349fde3b

Provenance: helper lemma. OP-309; arithmetic reduction for the splice in experiment 41726.

At order 16+56m, the P3 congruence improves the cubic uncovered-density bound to 4+20m.
-/

theorem op309_near_extremal_p3_upper_arithmetic (m k u : ℕ)
    (hcard : 16 + 56 * m = 3 * k + u)
    (hbound : 14 * u ≤ 5 * (16 + 56 * m)) : u ≤ 4 + 20 * m := by
  omega
