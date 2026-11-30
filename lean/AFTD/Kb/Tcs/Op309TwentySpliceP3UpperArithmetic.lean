import AFTD.Prelude

/-!
# op309_twenty_splice_p3_upper_arithmetic

Topic: graphs   Node: 7d59f750db7a

Provenance: helper lemma. OP-309; arithmetic reduction for the girth-five paired splice in experiment 41806.

At order 20+56m, the P3 congruence improves the cubic uncovered-density bound to 5+20m.
-/

theorem op309_twenty_splice_p3_upper_arithmetic (m k u : ℕ)
    (hcard : 20 + 56 * m = 3 * k + u)
    (hbound : 14 * u ≤ 5 * (20 + 56 * m)) : u ≤ 5 + 20 * m := by
  omega
