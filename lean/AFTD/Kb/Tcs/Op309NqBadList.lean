import AFTD.Prelude

/-!
# op309_nq_bad_list

Topic: graphs   Node: 60c1dcfe9265

Provenance: helper lemma. step towards op309_girth6_near_quarter_bad_p3_forest

The ten edges of the five bad P3s selected in copy 0, with centres 2, 7, 0, 5, 1.
-/

/-- The five P3s selected in copy 0, as an ordered list of their ten edges. -/
def op309_nq_bad_list : List (Fin 16 × Fin 16) := [(2, 8), (2, 12), (7, 11), (7, 14), (0, 9), (3, 9), (5, 10), (6, 10), (1, 13), (4, 13)]
