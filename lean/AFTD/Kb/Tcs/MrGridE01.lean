import AFTD.Prelude

/-!
# mr_grid_e01

Topic: information   Node: 1a1f0a7498f1

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The one-edge row-pair set $\{(0,1)\}$; canonical representative of the shape $\{1\}$.
-/

/-- Canonical edge set of shape {1}. -/
noncomputable def mr_grid_e01 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5))}
