import AFTD.Prelude

/-!
# digraph_is_path

Topic: graphs   Node: a7afd200a120

Provenance: formalization of a published result. Source: arXiv:2611.36316 Section 1

A directed path in a digraph D is a non-empty sequence of distinct vertices with a directed edge from each vertex to the next.
-/

/-- A directed path in a digraph D is a nonempty list of distinct vertices with an arc between consecutive vertices. -/
def digraph_is_path {V : Type*} (D : Digraph V) (p : List V) : Prop := p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj
