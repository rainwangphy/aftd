import AFTD.Prelude

/-!
# digraph_is_locating_set

Topic: graphs   Node: 8335ca5e2bdd

Provenance: formalization of a published result. Source: arXiv:2612.30319, Section 1

For a directed graph D of type Digraph V on a type V, a subset S of vertices (of type Set V) is a locating set (digraph_is_locating_set D S) if for all vertices u and v outside S with u ≠ v, {w ∈ S | D.Adj w u} ≠ {w ∈ S | D.Adj w v}.
-/

/-- A subset of vertices in a directed graph is a locating set if all distinct vertices outside the set have distinct in-neighbourhoods within the set. -/
def digraph_is_locating_set {V : Type*} (D : Digraph V) (S : Set V) : Prop := ∀ u v : V, u ∉ S → v ∉ S → u ≠ v →
    {w ∈ S | D.Adj w u} ≠ {w ∈ S | D.Adj w v}
