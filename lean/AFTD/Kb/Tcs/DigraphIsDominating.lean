import AFTD.Prelude

/-!
# digraph_is_dominating

Topic: graphs   Node: af7303f054ee

Provenance: formalization of a published result. Source: arXiv:2612.30319, Section 1

A subset S of vertices in a digraph D is a dominating set if every vertex v outside S has an in-neighbour in S (that is, there exists u ∈ S such that D.Adj u v).
-/

/-- A subset of vertices in a digraph is dominating if every vertex outside the set has an in-neighbour in the set. -/
def digraph_is_dominating {V : Type*} (D : Digraph V) (S : Set V) : Prop := ∀ v : V, v ∉ S → ∃ u ∈ S, D.Adj u v
