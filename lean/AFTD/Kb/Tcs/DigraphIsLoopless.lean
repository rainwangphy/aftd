import AFTD.Prelude

/-!
# digraph_is_loopless

Topic: combinatorics   Node: e7af38fe55c7

Provenance: formalization of a published result. Source: arXiv:2612.28217, Section 2

Given a type V and a directed graph D : Digraph V, digraph_is_loopless D is defined as the proposition that for every vertex v : V, v is not adjacent to itself in D, that is, ¬ D.Adj v v.
-/

/-- A directed graph D : Digraph V is loopless if it has no self-loops. -/
def digraph_is_loopless {V : Type*} (D : Digraph V) : Prop := ∀ v : V, ¬ D.Adj v v
