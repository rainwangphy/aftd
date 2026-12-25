import AFTD.Prelude

/-!
# mr_grid_e01_12_23

Topic: information   Node: ade6d1d10669

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The three-edge row-pair set $\{(0,1),(1,2),(2,3)\}$; canonical representative of the shape $\{3\}$ (a directed path of length 3).
-/

/-- Canonical edge set of shape {3}. -/
noncomputable def mr_grid_e01_12_23 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5)), ((1 : Fin 5), (2 : Fin 5)), ((2 : Fin 5), (3 : Fin 5))}
