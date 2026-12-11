import AFTD.Prelude

/-!
# slow_exact_nim_k6_misere_ten_witness

Topic: combinatorial_games   Node: 71034a620ef7

Provenance: helper lemma. step towards op_2051_slow_exact_nim_misere_bound_negation

slow_exact_nim_k6_misere_ten_witness is the position on 8 piles with pile sizes 2, 22, 25, 27, 29, 29, 29, 30.
-/

/-- The 8-pile position in slow exact 6-Nim assigning pile sizes 2, 22, 25, 27, 29, 29, 29, 30. -/
def slow_exact_nim_k6_misere_ten_witness : Fin 8 → ℕ := ![2, 22, 25, 27, 29, 29, 29, 30]
