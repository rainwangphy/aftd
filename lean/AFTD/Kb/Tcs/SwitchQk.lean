import AFTD.Prelude

/-!
# switch_qk

Topic: learning   Node: 96de270b30a1

Provenance: formalization of a published result. Source: arXiv:2611.28727 Fig. 9

The function switch_qk maps natural numbers k and d to a natural number, defined recursively by cases: if d ≤ k then d + 1; else if d < (3 * k + 1) / 2 + k then 2 * d + 1 - k; else if k = 0 then 0; else 2 * switch_qk k (d - k).
-/

/-- The piecewise threshold sequence Q_k(d) for switch budget k and depth d. -/
def switch_qk (k d : ℕ) : ℕ :=
  if d ≤ k then d + 1
  else if d < (3 * k + 1) / 2 + k then 2 * d + 1 - k
  else if k = 0 then 0
  else 2 * switch_qk k (d - k)
termination_by d
decreasing_by omega
