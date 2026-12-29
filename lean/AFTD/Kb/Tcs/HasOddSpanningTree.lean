import AFTD.Prelude

/-!
# has_odd_spanning_tree

Topic: graphs   Node: 4205025297cf

Provenance: formalization of a published result. Source: arXiv:2612.42630 Section 1

A simple graph G on a finite vertex set V contains an odd spanning tree if there exists a tree T on V with edge set contained in G such that the degree of every vertex in T is odd.
-/

/-- A simple graph has an odd spanning tree if it has a spanning tree in which every vertex has odd degree. -/
def has_odd_spanning_tree {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by classical exact ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v : V, Odd (T.degree v)
