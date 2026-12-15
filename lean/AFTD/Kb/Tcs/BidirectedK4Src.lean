import AFTD.Prelude

/-!
# bidirected_k4_src

Topic: graphs   Node: c3255eebb703

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Source map for the canonical edge list of K4 on Fin 4 with edges (0,1),(0,2),(0,3),(1,2),(1,3),(2,3).
-/

/-- Source endpoints of the canonical K4 edge ordering. -/
def bidirected_k4_src : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
