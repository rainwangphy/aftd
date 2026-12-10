import AFTD.Prelude

/-!
# cluster_graph_of_setoid

Topic: graphs   Node: 3a7ee7b8fcc4

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1

For an arbitrary type V and an equivalence relation P : Setoid V on V, the associated cluster graph is the simple graph on V where two vertices are adjacent if and only if they are distinct and related by P.
-/

/-- The cluster graph on an arbitrary type V associated to an equivalence relation P on V. -/
def cluster_graph_of_setoid {V : Type*} (P : Setoid V) : SimpleGraph V := SimpleGraph.fromRel P.r
