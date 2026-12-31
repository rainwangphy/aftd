import AFTD.Prelude

/-!
# unit_interval_coloring_params

Topic: online_algorithms   Node: b23ad86c6177

Provenance: helper lemma. arXiv:2612.41520 Section 3

For every integer ω ≥ 2, let b = (3 * ω + 1) / 5, a = ω - b, c = b - a, and d = a / 2 in integer arithmetic. Then a + b = ω, a + b + c + a = (8 * ω + 1) / 5, d + c ≤ a, c ≤ d + 1, 2 * a + c ≤ ω, and b + d + c ≤ ω.
-/

/-- Arithmetic parameter identities and bounds for the 7-phase online unit interval coloring strategy. -/
theorem unit_interval_coloring_params (ω : ℕ) (hω : 2 ≤ ω) :
    let b := (3 * ω + 1) / 5
    let a := ω - b
    let c := b - a
    let d := a / 2
    a + b = ω ∧
    a + b + c + a = (8 * ω + 1) / 5 ∧
    d + c ≤ a ∧
    c ≤ d + 1 ∧
    2 * a + c ≤ ω ∧
    b + d + c ≤ ω := by
  omega
