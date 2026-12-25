import AFTD.Prelude

/-!
# mr_grid_cC5

Topic: information   Node: 280528ebc41c

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The edge set of the directed row cycle $0 \to 1 \to 2 \to 3 \to 4 \to 0$ (five edges).
-/

/-- Edge set of the canonical 5-edge row cycle. -/
noncomputable def mr_grid_cC5 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5)), ((1 : Fin 5), (2 : Fin 5)), ((2 : Fin 5), (3 : Fin 5)), ((3 : Fin 5), (4 : Fin 5)), ((4 : Fin 5), (0 : Fin 5))}
