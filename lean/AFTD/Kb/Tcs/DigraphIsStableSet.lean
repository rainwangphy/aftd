import AFTD.Prelude

/-!
# digraph_is_stable_set

Topic: graphs   Node: 16611f431d67

Provenance: formalization of a published result. Source: arXiv:2611.36316 Section 1

A set of vertices S in a digraph D : Digraph V is stable (independent) if for all distinct vertices u, v ∈ S, there is no arc between them, so neither D.Adj u v nor D.Adj v u holds.
-/

/-- A vertex subset S in a digraph D is stable if no two distinct vertices of S are adjacent. -/
def digraph_is_stable_set {V : Type*} (D : Digraph V) (S : Set V) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ (D.Adj u v ∨ D.Adj v u)
