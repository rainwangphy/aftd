import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAnchorFree
import AFTD.Kb.Tcs.SimpleGraphIsVertexInducedCovered
import AFTD.Kb.Tcs.SimpleGraphAnchorFreeOfVertexInducedCovered
import AFTD.Kb.Tcs.SimpleGraphIsVertexInducedCoveredOfAnchorFree

/-!
# simple_graph_anchor_free_iff_vertex_induced_covered

Topic: graphs   Node: 65f20e4f2cc8

Provenance: formalization of a published result. Source: arXiv:2611.32711, Lemma 3.10

A finite simple graph G is anchor-free if and only if for every non-empty vertex subset s of G (with 0 < s.card), G is vertex induced covered by the induced subgraph G[s].
-/

/-- Covering characterization of anchor-free graphs: a finite simple graph is anchor-free iff every non-empty induced subgraph vertex induced covers G. -/
theorem simple_graph_anchor_free_iff_vertex_induced_covered {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    simple_graph_is_anchor_free G ↔
      ∀ s : Finset V, 0 < s.card →
        simple_graph_is_vertex_induced_covered G (G.induce (s : Set V)) := by
  constructor
  · intro h s hs
    exact simple_graph_is_vertex_induced_covered_of_anchor_free G h s hs
  · intro h
    exact simple_graph_anchor_free_of_vertex_induced_covered G h
