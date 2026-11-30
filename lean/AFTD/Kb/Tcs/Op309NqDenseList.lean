import AFTD.Prelude

/-!
# op309_nq_dense_list

Topic: graphs   Node: e18ffb46b723

Provenance: helper lemma. step towards op309_girth6_near_quarter_bad_p3_forest

The eight edges of the four dense P3s selected in each copy other than copy 0, with centres 0, 3, 6, 7.
-/

/-- The four P3s selected in every copy other than copy 0, as an ordered list of their eight edges. -/
def op309_nq_dense_list : List (Fin 16 × Fin 16) := [(0, 8), (0, 9), (3, 11), (3, 12), (6, 10), (6, 13), (7, 14), (7, 15)]
