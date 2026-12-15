import AFTD.Prelude

/-!
# bidirected_k4_tgt

Topic: graphs   Node: bf4519630c08

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Target map for the canonical edge list of K4 on Fin 4.
-/

/-- Target endpoints of the canonical K4 edge ordering. -/
def bidirected_k4_tgt : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
