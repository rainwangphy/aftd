import AFTD.Prelude
import AFTD.Kb.Tcs.Op309NqBadList
import AFTD.Kb.Tcs.Op309NqDenseList

/-!
# op309_nq_is_sel

Topic: graphs   Node: 89ee212932d8

Provenance: helper lemma. step towards op309_girth6_near_quarter_bad_p3_forest

An edge of the cover is selected iff it is one of the five bad P3 edges inside copy 0, or one of the four dense P3 edges inside a copy other than 0.
-/

/-- Selected-edge predicate: copy 0 uses the bad list, every other copy the dense list. No port edge is ever selected. -/
def op309_nq_is_sel (t : ℕ) (e : Sym2 (Fin t × Fin 16)) : Prop := ∃ (i : Fin t) (a b : Fin 16),
  (a, b) ∈ (if (i : ℕ) = 0 then op309_nq_bad_list else op309_nq_dense_list) ∧
    e = s((i, a), (i, b))
