import AFTD.Prelude

/-!
# mr_grid_pairPerm

Topic: information   Node: fc5eee5e5c06

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The permutation of ordered row pairs induced by a permutation of the five rows.
-/

/-- Induced permutation on ordered pairs of rows. -/
noncomputable def mr_grid_pairPerm (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5 × Fin 5) := { toFun := fun e => (π e.1, π e.2), invFun := fun e => (π.symm e.1, π.symm e.2), left_inv := by intro e; simp, right_inv := by intro e; simp }
