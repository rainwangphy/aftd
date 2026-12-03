import AFTD.Prelude

/-!
# is_perfect_code

Topic: graphs   Node: f96bb84ecd33

Provenance: formalization of a published result. Source: arXiv:2611.41121, Section 1

A set C of vertices in a simple graph G is a perfect code if for every vertex v of G, there exists a unique vertex c ∈ C such that c = v or G.Adj c v.
-/

/-- A set C of vertices in a simple graph G is a perfect code if every vertex has a unique closed neighbor in C. -/
def is_perfect_code {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop := ∀ v : V, ∃! c, c ∈ C ∧ (c = v ∨ G.Adj c v)
