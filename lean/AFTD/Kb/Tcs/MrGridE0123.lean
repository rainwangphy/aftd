import AFTD.Prelude

/-!
# mr_grid_e01_23

Topic: information   Node: 5b122e5a990f

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The two-edge row-pair set $\{(0,1),(2,3)\}$; canonical representative of the shape $\{1,1\}$ (two vertex-disjoint edges).
-/

/-- Canonical edge set of shape {1,1}. -/
noncomputable def mr_grid_e01_23 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5)), ((2 : Fin 5), (3 : Fin 5))}
