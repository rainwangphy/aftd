import AFTD.Prelude

/-!
# bidirected_k33_tgt

Topic: graphs   Node: 696d4e56bdfb

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Target map for the canonical edge list of K3,3 on Fin 6.
-/

/-- Target endpoints of the canonical K3,3 edge ordering. -/
def bidirected_k33_tgt : Fin 9 → Fin 6 := ![3, 4, 5, 3, 4, 5, 3, 4, 5]
