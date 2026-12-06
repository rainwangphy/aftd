import AFTD.Prelude

/-!
# digraph_induce

Topic: graphs   Node: 5ba3640d5b62

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 1

Given a directed graph D : Digraph V and a finite subset S : Finset V, digraph_induce D S is the directed graph on S (as a subtype) with adjacency relation relating u and v if and only if D.Adj u.1 v.1.
-/

/-- Induced subdigraph on a finite vertex set S -/
def digraph_induce {V : Type*} (D : Digraph V) (S : Finset V) : Digraph S where Adj u v := D.Adj u.1 v.1
