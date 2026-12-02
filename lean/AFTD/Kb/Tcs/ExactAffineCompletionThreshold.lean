import AFTD.Prelude

/-!
# exact_affine_completion_threshold

Topic: combinatorics   Node: 845a3c7ce4ca

Provenance: formalization of a published result. Source: arXiv:2611.38615, Section 2, equation (2)

For any natural number t, the exact affine completion threshold Q(t) is defined by Q(t) = max (6 * t) ((t + 1) * (t + 2) / 2).
-/

/-- The threshold Q(t) = max{6t, (t+1)(t+2)/2} for exact affine completion. -/
def exact_affine_completion_threshold (t : ℕ) : ℕ := max (6 * t) ((t + 1) * (t + 2) / 2)
