import AFTD.Prelude

/-!
# two_connected_mu

Topic: graphs   Node: 14592cb76b00

Provenance: formalization of a published result. Source: arXiv:2612.00029 Section 8.3

For integers l ≥ 1 and m ≥ 0, let m = ql + r with 0 ≤ r < l; the balanced gap sum mu_l(m) is defined by (l - r) * choose(q + 1, 2) + r * choose(q + 2, 2).
-/

/-- The balanced gap sum mu_l(m) for subset size l and excess vertices m in a 2-connected graph. -/
def two_connected_mu (l m : ℕ) : ℕ :=
  let q := m / l
  let r := m % l
  (l - r) * (q + 1).choose 2 + r * (q + 2).choose 2
