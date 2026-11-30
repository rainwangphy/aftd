import AFTD.Prelude

/-!
# op309_nq_base_list

Topic: graphs   Node: 9a25ad43cc43

Provenance: helper lemma. step towards op309_girth6_near_quarter_bad_p3_forest

The 23 edges of the 16-vertex cubic girth-six base graph with the port edge (6,15) deleted, as an ordered list of oriented pairs.
-/

/-- The 23 edges of the base graph other than the port edge (6,15); intra-copy adjacency of the cyclic cover. -/
def op309_nq_base_list : List (Fin 16 × Fin 16) := [(0, 8), (0, 9), (0, 10), (1, 8), (1, 11), (1, 13), (2, 8), (2, 12), (2, 15), (3, 9),
  (3, 11), (3, 12), (4, 9), (4, 13), (4, 14), (5, 10), (5, 12), (5, 14), (6, 10), (6, 13),
  (7, 11), (7, 14), (7, 15)]
