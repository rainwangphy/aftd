import AFTD.Prelude

/-!
# bidirected_prism_tgt

Topic: graphs   Node: 1bb5bf7c02ca

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Target map for the canonical edge list of the triangular prism on Fin 6.
-/

/-- Target endpoints of the canonical triangular prism edge ordering. -/
def bidirected_prism_tgt : Fin 9 → Fin 6 := ![1, 2, 0, 4, 5, 3, 3, 4, 5]
