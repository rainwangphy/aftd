import AFTD.Prelude

/-!
# mr_grid_e01_12

Topic: information   Node: a40a344e3436

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The two-edge row-pair set $\{(0,1),(1,2)\}$; canonical representative of the shape $\{2\}$ (a directed path of length 2).
-/

/-- Canonical edge set of shape {2}. -/
noncomputable def mr_grid_e01_12 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5)), ((1 : Fin 5), (2 : Fin 5))}
