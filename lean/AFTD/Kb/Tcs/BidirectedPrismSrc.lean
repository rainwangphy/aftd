import AFTD.Prelude

/-!
# bidirected_prism_src

Topic: graphs   Node: 6f7f2baccaf8

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Source map for the canonical edge list of the triangular prism on Fin 6: edges (0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5).
-/

/-- Source endpoints of the canonical triangular prism edge ordering. -/
def bidirected_prism_src : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2]
