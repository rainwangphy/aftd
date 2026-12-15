import AFTD.Prelude

/-!
# bidirected_k33_src

Topic: graphs   Node: bfb8ba5d2505

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Source map for the canonical edge list of K3,3 on Fin 6: edges (i, 3+j) for i,j in {0,1,2}, listed in lexicographic order.
-/

/-- Source endpoints of the canonical K3,3 edge ordering. -/
def bidirected_k33_src : Fin 9 → Fin 6 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
