import AFTD.Prelude

/-!
# TransitionSystem

Topic: integer_programming   Node: cb9ad2278cc6

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 2

A transition system for a half-integral subtour LP point x on V is a 2-regular multigraph of old copies on the 2n corners V × Fin 2, with no edges between corners of the same vertex, whose multiplicities project to 2x between any pair of distinct vertices.
-/

/-- A transition system pairing the four incidences at each vertex into two corners of degree two. -/
structure TransitionSystem {V : Type*} [Fintype V] [DecidableEq V] (x : Sym2 V → ℝ) where
  old_copies : Sym2 (V × Fin 2) → ℕ
  no_self_vertex : ∀ (v : V) (i j : Fin 2), old_copies s((v, i), (v, j)) = 0
  projection : ∀ u v : V, u ≠ v →
    (∑ i : Fin 2, ∑ j : Fin 2, (old_copies s((u, i), (v, j)) : ℝ)) = 2 * x s(u, v)
  corner_degree : ∀ (v : V) (i : Fin 2),
    (∑ u : V, ∑ j : Fin 2, old_copies s((v, i), (u, j))) = 2
