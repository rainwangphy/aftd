import AFTD.Prelude

/-!
# nine_edge_four_graph

Topic: combinatorics   Node: 648beab06c68

Provenance: formalization of a published result. Source: arXiv:2612.36690, Lemma 3.1

The explicit 4-uniform hypergraph on 9 vertices {0,1,...,8} with the nine edges {0,1,2,4}, {0,1,3,4}, {0,2,4,5}, {0,1,5,8}, {0,3,5,7}, {0,3,5,8}, {0,3,6,7}, {1,3,5,7}, {2,3,6,7}.
-/

/-- The explicit 9-edge 4-uniform hypergraph on 9 vertices from Lemma 3.1 of arXiv:2612.36690. -/
def nine_edge_four_graph : Finset (Finset (Fin 9)) :=
  { {0, 1, 2, 4},
    {0, 1, 3, 4},
    {0, 2, 4, 5},
    {0, 1, 5, 8},
    {0, 3, 5, 7},
    {0, 3, 5, 8},
    {0, 3, 6, 7},
    {1, 3, 5, 7},
    {2, 3, 6, 7} }
