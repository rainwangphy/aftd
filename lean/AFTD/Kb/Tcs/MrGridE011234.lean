import AFTD.Prelude

/-!
# mr_grid_e01_12_34

Topic: information   Node: 800bfd65bffa

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The three-edge row-pair set $\{(0,1),(1,2),(3,4)\}$; canonical representative of the shape $\{2,1\}$ (a path of length 2 plus a disjoint edge).
-/

/-- Canonical edge set of shape {2,1}. -/
noncomputable def mr_grid_e01_12_34 : Finset (Fin 5 × Fin 5) := {((0 : Fin 5), (1 : Fin 5)), ((1 : Fin 5), (2 : Fin 5)), ((3 : Fin 5), (4 : Fin 5))}
