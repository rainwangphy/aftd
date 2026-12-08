import AFTD.Prelude

/-!
# crossingEdgesGraph

Topic: graphs   Node: 79b4743125f8

Provenance: helper lemma. test graph for the sanity lemma crossing_edges_graph_is_thrackleable of the thrackle definition (OP-3126)

crossingEdgesGraph is the simple graph on Fin 4 with exactly the two disjoint edges {0,1} and {2,3} (SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}).
-/

def crossingEdgesGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
