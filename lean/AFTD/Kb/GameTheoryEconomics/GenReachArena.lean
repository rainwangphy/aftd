import AFTD.Prelude

/-!
# GenReachArena

Topic: combinatorial_games   Node: 9ca34a818b15

Provenance: formalization of a published result. Source: arXiv:2611.38855, Def. 2.1

A generalized reachability arena is a directed graph on a vertex type V where each vertex has at least one outgoing edge, and vertices are partitioned between Eve and Adam (represented by the predicate is_adam).
-/

/-- A two-player game arena for generalized reachability games. -/
structure GenReachArena (V : Type*) where
  edge : V → V → Prop
  is_adam : V → Prop
  has_edge : ∀ u : V, ∃ v : V, edge u v
