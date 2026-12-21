import AFTD.Prelude

/-!
# simple_graph_contract_edge

Topic: graphs   Node: 6c77204c5f6a

Provenance: formalization of a published result. Source: arXiv:2612.25268, Section 1, definitions preceding Proposition 3. The first endpoint represents the merged vertex. The formula is total, with the paper using it only when u and v are adjacent.

For a simple graph G on V and vertices u,v, simple_graph_contract_edge G u v is the simple graph on the vertices other than v, formed by symmetrizing the relation that x and y are adjacent in G or x equals u and v is adjacent to y in G, with loops removed. On an edge uv this contracts v into u and suppresses loops and parallel edges.
-/

def simple_graph_contract_edge {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph {w : V // w ≠ v} :=
  SimpleGraph.fromRel fun x y => G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val)
