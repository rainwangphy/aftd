import AFTD.Prelude

/-!
# unit_interval_coloring_parameters

Topic: online_algorithms   Node: 94f1589c3859

Provenance: helper lemma. arXiv:2612.41520 Section 3

For every natural number ω ≥ 2, the phase parameters b = (3 * ω + 1) / 5, a = ω - b, and c = b - a satisfy a + b + c + a = (8 * ω + 1) / 5.
-/

/-- Identity showing that the sum of colors forced across the phases equals (8 * ω + 1) / 5. -/
theorem unit_interval_coloring_parameters (ω : ℕ) (hω : 2 ≤ ω) :
    let b := (3 * ω + 1) / 5
    let a := ω - b
    let c := b - a
    a + b + c + a = (8 * ω + 1) / 5 := by
  intro b a c
  omega
