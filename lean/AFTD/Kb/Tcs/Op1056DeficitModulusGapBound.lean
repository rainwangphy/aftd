import AFTD.Prelude

/-!
# op1056_deficit_modulus_gap_bound

Topic: combinatorics   Node: e89056aa80f3

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; arithmetic split for a unit-locator modulus.

Let c,d,S,m,L be natural numbers with c positive, c at most d and m at most c+L. If the first-tail capacity c+d+S-1 is less than 2m, then S is at most 2L.
-/

theorem op1056_deficit_modulus_gap_bound (c d S m L : ℕ) (hc : 0 < c) (hcd : c ≤ d)
    (hm : m ≤ c+L) (fail : c+d+S-1 < 2*m) : S ≤ 2*L := by
  omega
