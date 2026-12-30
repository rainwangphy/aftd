import AFTD.Prelude

/-!
# unit_interval_coloring_clique_sizes

Topic: online_algorithms   Node: 4b0ad4304c0b

Provenance: helper lemma. arXiv:2612.41520 Section 3

For every natural number ω ≥ 2, the strategy parameters b = (3 * ω + 1) / 5, a = ω - b, c = b - a, and d = a / 2 satisfy d + c ≤ a, a + b = ω, a + c ≤ ω, and b + d + c ≤ ω.
-/

/-- Parameter bounds guaranteeing that every clique in the 7-phase strategy has size at most ω. -/
theorem unit_interval_coloring_clique_sizes (ω : ℕ) (hω : 2 ≤ ω) :
    let b := (3 * ω + 1) / 5
    let a := ω - b
    let c := b - a
    let d := a / 2
    d + c ≤ a ∧ a + b = ω ∧ a + c ≤ ω ∧ b + d + c ≤ ω := by
  omega
