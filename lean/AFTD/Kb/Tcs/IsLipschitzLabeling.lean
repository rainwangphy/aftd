import AFTD.Prelude

/-!
# is_lipschitz_labeling

Topic: combinatorics   Node: 7db7366f38c7

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

An integer-valued function f on the vertices of a graph G is 1-Lipschitz if |f(u) - f(v)| ≤ 1 for every edge uv of G.
-/

/-- An integer-valued labeling on the vertices of a graph is 1-Lipschitz if adjacent vertices have labels differing by at most 1. -/
def is_lipschitz_labeling {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → |f u - f v| ≤ 1
