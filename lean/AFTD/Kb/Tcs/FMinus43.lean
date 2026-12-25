import AFTD.Prelude

/-!
# f_minus_4_3

Topic: graphs   Node: b0a6ba6c200f

Provenance: formalization of a published result. Source: arXiv:2612.38727 Lemma 2.2

The explicit 12-edge reduced 4-uniform hypergraph on 16 vertices {0, ..., 15} with the twelve 4-element edges {0,1,2,6}, {0,2,6,7}, {3,4,5,6}, {3,5,6,7}, {1,2,8,9}, {1,3,8,9}, {1,3,10,11}, {2,3,10,11}, {2,3,12,13}, {2,4,12,13}, {2,4,14,15}, and {3,4,14,15}.
-/

/-- The explicit 12-edge reduced 4-uniform hypergraph F^{-}_{4,3} on 16 vertices from arXiv:2612.38727. -/
def f_minus_4_3 : Finset (Finset (Fin 16)) :=
  { {0, 1, 2, 6},
    {0, 2, 6, 7},
    {3, 4, 5, 6},
    {3, 5, 6, 7},
    {1, 2, 8, 9},
    {1, 3, 8, 9},
    {1, 3, 10, 11},
    {2, 3, 10, 11},
    {2, 3, 12, 13},
    {2, 4, 12, 13},
    {2, 4, 14, 15},
    {3, 4, 14, 15} }
