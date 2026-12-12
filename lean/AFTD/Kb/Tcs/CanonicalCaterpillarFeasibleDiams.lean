import AFTD.Prelude

/-!
# canonical_caterpillar_feasible_diams

Topic: graphs   Node: dc45a5f58a01

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 4.1, Eq. 4

For natural numbers n and Δ, `canonical_caterpillar_feasible_diams n Δ` is defined as the Finset of natural numbers `Finset.Icc ((n + 2 * Δ - 5) / (Δ - 1)) (n - Δ + 1)`, representing the feasible diameters of canonical caterpillars of order n and maximum degree Δ.
-/

/-- The set of feasible diameters for canonical caterpillars of order n and maximum degree Δ. -/
def canonical_caterpillar_feasible_diams (n Δ : ℕ) : Finset ℕ := Finset.Icc ((n + 2 * Δ - 5) / (Δ - 1)) (n - Δ + 1)
