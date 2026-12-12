import AFTD.Prelude

/-!
# ecd_conflict_graph

Topic: graphs   Node: a0a6860c44ea

Provenance: formalization of a published result. Source: arXiv:2611.41240 Section 1

The conflict graph of a family D of subgraphs of a simple graph G has vertex set D, where two distinct subgraphs are adjacent if and only if they share a vertex.
-/

/-- The conflict graph of an even cycle decomposition, where two distinct cycles are adjacent if they share a vertex. -/
def ecd_conflict_graph {V : Type*} (G : SimpleGraph V) (𝒟 : Set G.Subgraph) : SimpleGraph 𝒟 := SimpleGraph.fromRel fun C₁ C₂ => ∃ v : V, v ∈ C₁.1.verts ∧ v ∈ C₂.1.verts
