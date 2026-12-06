import AFTD.Prelude

/-!
# diamond_simple_graph

Topic: graphs   Node: 4bfb60bcb883

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 1, line 102

The diamond graph on four vertices is the complete graph on four vertices minus a single edge.
-/

/-- The diamond graph on Fin 4, formed by removing one edge from K_4. -/
def diamond_simple_graph : SimpleGraph (Fin 4) := (SimpleGraph.completeGraph (Fin 4)).deleteEdges {s(0, 1)}
