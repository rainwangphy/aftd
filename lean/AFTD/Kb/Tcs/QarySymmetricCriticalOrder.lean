import AFTD.Prelude

/-!
# qary_symmetric_critical_order

Topic: information   Node: 28bba9115e48

Provenance: formalization of a published result. Source: arXiv:2612.13851 Eq. (7)

For a natural number q and real numbers v and u, the critical order threshold `qary_symmetric_critical_order q v u` is defined as (1 / 2) * (1 + Real.sqrt (1 + (16 * v) / (8 * v + 3 * ((q : ℝ) - 2) * (v - u)^2))).
-/

/-- The critical order threshold ρ_c(W) for a q-ary symmetric channel with alphabet size q : ℕ and transition parameters v, u : ℝ. -/
noncomputable def qary_symmetric_critical_order (q : ℕ) (v u : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.sqrt (1 + (16 * v) / (8 * v + 3 * ((q : ℝ) - 2) * (v - u) ^ 2)))
